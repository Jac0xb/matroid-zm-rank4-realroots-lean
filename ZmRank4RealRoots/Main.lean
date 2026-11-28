module

public import ZmRank4RealRoots.Discriminant
public import Mathlib.Analysis.Real.Sqrt

/-!
# Real-Rootedness of Matroid `Z`-Polynomials in Rank `≤ 4` — Main Exports

Combines:
1. Elementary quadratic factorization helper (`quad_real_factor`) and palindromic splitting
   for ranks `0, 1, 2, 3, 4` (Lemma 2.1(3)) via `Real.sqrt`.
2. Calibration witnesses `U_{2, 3} ⊕ U_{2, 3}` (`Δ₄ = 0`) and `U_{4, 5}` (`Δ₄ = 28`).
3. All six exported `ZmRank4RealRoots.*` theorems matching `Challenge.lean` verbatim.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank4RealRoots

namespace FinMatroid

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Basis Lower Bound `M.rank ≤ W_{r - 1}(M)` and Real-Rootedness Algebra -/

/-- Any finite matroid `M` contains a subset `B` of cardinality `M.rank` and rank `M.rank`. -/
private lemma exists_basis_card_eq (M : FinMatroid α) :
    ∀ k : ℕ, k ≤ M.rank → ∃ B : Finset α, B.card = k ∧ M.rk B = k := by
  intro k
  induction k with
  | zero =>
    intro _; exact ⟨∅, Finset.card_empty, M.rk_empty⟩
  | succ k ih =>
    intro hk
    obtain ⟨B, hBc, hBr⟩ := ih (by omega)
    have hnot : ¬ (Finset.univ ⊆ M.cl B) := fun hsub => by
      have h := M.rk_mono hsub; rw [M.rk_cl, hBr] at h; change M.rank ≤ k at h; omega
    obtain ⟨x, _, hxcl⟩ := Finset.not_subset.mp hnot
    have hxB : x ∉ B := fun h => hxcl (M.subset_cl B h)
    have hlt : M.rk B < M.rk (insert x B) := by
      have hne := (M.mem_cl_iff).not.mp hxcl
      have hle := M.rk_mono (Finset.subset_insert x B)
      omega
    have hle1 := M.rk_insert_le_add_one B x
    exact ⟨insert x B, by rw [Finset.card_insert_of_notMem hxB, hBc], by omega⟩

/-- For any finite matroid `M` of rank `r ≥ 1`, `r ≤ (M.slice M.botFlat Finset.univ (r - 1)).card`. -/
private lemma rank_le_card_hyperplanes (M : FinMatroid α) (hr : 1 ≤ M.rank) :
    M.rank ≤ (M.slice M.botFlat Finset.univ (M.rank - 1)).card := by
  obtain ⟨B, hBc, hBr⟩ := M.exists_basis_card_eq M.rank le_rfl
  let f : α → Finset α := fun x => M.cl (B.erase x)
  have hf_rk : ∀ x ∈ B, M.rk (B.erase x) = M.rank - 1 := by
    intro x hx
    have h1 : M.rk (B.erase x) ≤ (B.erase x).card := M.rk_le_card _
    rw [Finset.card_erase_of_mem hx, hBc] at h1
    have h2 : M.rk (insert x (B.erase x)) ≤ M.rk (B.erase x) + 1 := M.rk_insert_le_add_one _ x
    rw [Finset.insert_erase hx, hBr] at h2
    omega
  have hf_mem : ∀ x ∈ B, f x ∈ M.slice M.botFlat Finset.univ (M.rank - 1) := by
    intro x hx
    refine (M.mem_slice_iff).mpr ⟨M.isFlat_cl _, M.botFlat_subset_of_isFlat (M.isFlat_cl _),
      Finset.subset_univ _, by rw [M.rk_cl, hf_rk x hx, M.rk_botFlat, zero_add]⟩
  have hf_notmem : ∀ x ∈ B, x ∉ f x := fun x hx hxcl => by
    have hsub : B ⊆ f x := by
      intro y hy; by_cases hyx : y = x
      · exact hyx ▸ hxcl
      · exact M.subset_cl _ (Finset.mem_erase.mpr ⟨hyx, hy⟩)
    have h := M.rk_mono hsub; rw [hBr, M.rk_cl, hf_rk x hx] at h; omega
  have hf_inj : Set.InjOn f (B : Set α) := by
    intro x hx y hy heq
    by_contra hne
    have hx_in : x ∈ f y := M.subset_cl _ (Finset.mem_erase.mpr ⟨hne, hx⟩)
    exact hf_notmem x hx (heq ▸ hx_in)
  have hsub : B.image f ⊆ M.slice M.botFlat Finset.univ (M.rank - 1) := by
    intro H hH; rcases Finset.mem_image.mp hH with ⟨x, hx, rfl⟩; exact hf_mem x hx
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hf_inj, hBc] at hc
  exact hc

/-- Every monic palindromic quadratic `X² + b X + 1` with `b ≥ 2` factors over `ℝ` into two
linear factors with strictly negative real roots. -/
private lemma quad_real_factor (b : ℝ) (hb : 2 ≤ b) :
    ∃ r₁ r₂ : ℝ, r₁ < 0 ∧ r₂ < 0 ∧
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) =
        Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + 1 := by
  have hd : 0 ≤ b ^ 2 - 4 := by nlinarith
  set s : ℝ := Real.sqrt (b ^ 2 - 4)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = b ^ 2 - 4 := Real.sq_sqrt hd
  have hs_lt : s < b := by nlinarith
  refine ⟨(-b - s) / 2, (-b + s) / 2, by linarith, by linarith, ?_⟩
  have hsum : (-b - s) / 2 + (-b + s) / 2 = -b := by ring
  have hprod : ((-b - s) / 2) * ((-b + s) / 2) = 1 := by nlinarith
  have hexp :
      (Polynomial.X - Polynomial.C ((-b - s) / 2)) * (Polynomial.X - Polynomial.C ((-b + s) / 2)) =
        Polynomial.X ^ 2 - Polynomial.C ((-b - s) / 2 + (-b + s) / 2) * Polynomial.X +
          Polynomial.C (((-b - s) / 2) * ((-b + s) / 2)) := by
    simp only [map_add, map_mul]; ring
  rw [hexp, hsum, hprod, map_neg, map_one]; ring

/-- Closed-form polynomial expansion of a rank-`r` (`r ≤ 4`) `Z`-polynomial. -/
private lemma zPoly_eq_of_rank4 (M : FinMatroid α) (hr : M.rank = 4) :
    M.zPoly = 1 + Polynomial.C (M.zPoly.coeff 1) * Polynomial.X +
      Polynomial.C (M.zPoly.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (M.zPoly.coeff 1) * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  ext k
  have hc0 : M.zPoly.coeff 0 = 1 := M.zPoly_coeff_zero
  have hc3 : M.zPoly.coeff 3 = M.zPoly.coeff 1 := by
    have h := M.zPoly_coeff_symm (k := 1) (by omega); rwa [hr] at h
  have hc4 : M.zPoly.coeff 4 = 1 := by rw [← hr]; exact M.zPoly_coeff_top
  match k with
  | 0 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp [hc0]
  | 1 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  | 2 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  | 3 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp [hc3]
  | 4 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp [hc4]
  | k + 5 =>
    rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow,
      show k + 5 ≠ 0 by omega, show 1 ≠ k + 5 by omega, show k + 5 ≠ 2 by omega,
      show k + 5 ≠ 3 by omega, show k + 5 ≠ 4 by omega, ↓reduceIte]
    ring

/-- Real-rootedness proof for every finite matroid `M` of rank `r ≤ 4`. -/
theorem zPoly_realRooted_of_rank_le_four_proof (M : FinMatroid α) (hr : M.rank ≤ 4) :
    ∃ roots : Fin M.rank → ℝ,
      (∀ i : Fin M.rank, roots i < 0) ∧
      M.zPoly.map (Int.castRingHom ℝ) =
        ∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i)) := by
  have hr_cases : M.rank = 0 ∨ M.rank = 1 ∨ M.rank = 2 ∨ M.rank = 3 ∨ M.rank = 4 := by omega
  rcases hr_cases with hr0 | hr1 | hr2 | hr3 | hr4
  · -- Rank `0`: `Z_M(t) = 1`.
    have h0 : ∀ i : Fin M.rank, False := fun i => by have := i.isLt; omega
    refine ⟨fun i => (h0 i).elim, fun i => (h0 i).elim, ?_⟩
    rw [Finset.prod_eq_one (fun i _ => (h0 i).elim)]
    have hZ : M.zPoly = 1 := by
      ext k
      match k with
      | 0 => simp [M.zPoly_coeff_zero]
      | k + 1 =>
        rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
        simp only [Polynomial.coeff_one, show k + 1 ≠ 0 by omega, ↓reduceIte]
    rw [hZ, Polynomial.map_one]
  · -- Rank `1`: `Z_M(t) = 1 + t = X - (-1)`.
    refine ⟨fun _ => (-1 : ℝ), fun _ => by norm_num, ?_⟩
    have hprod : (∏ _i : Fin M.rank, (Polynomial.X - Polynomial.C ((-1 : ℝ)))) =
        Polynomial.X + 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hr1, pow_one, map_neg, map_one, sub_neg_eq_add]
    rw [hprod]
    have hZ : M.zPoly = Polynomial.X + 1 := by
      ext k
      have hc1 : M.zPoly.coeff 1 = 1 := by rw [← hr1]; exact M.zPoly_coeff_top
      match k with
      | 0 => simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]; simp [M.zPoly_coeff_zero]
      | 1 => simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]; simp [hc1]
      | k + 2 =>
        rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
          show k + 2 ≠ 0 by omega, show 1 ≠ k + 2 by omega, ↓reduceIte, add_zero]
    rw [hZ, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  · -- Rank `2`: `Z_M(t) = 1 + z₁ t + t²`, `z₁ ≥ 2`.
    have hz1_ge2 : (2 : ℝ) ≤ (M.zPoly.coeff 1 : ℝ) := by
      have h1 : M.zPoly.coeff 1 = ((M.slice M.botFlat Finset.univ (M.rank - 1)).card : ℤ) :=
        M.zPoly_coeff_one (by omega)
      have h2 := M.rank_le_card_hyperplanes (by omega)
      have h3 : (2 : ℤ) ≤ M.zPoly.coeff 1 := by rw [h1]; exact_mod_cast (by omega : 2 ≤ (M.slice M.botFlat Finset.univ (M.rank - 1)).card)
      exact_mod_cast h3
    obtain ⟨r₀, r₁, hr0, hr1', hfac⟩ := quad_real_factor (M.zPoly.coeff 1 : ℝ) hz1_ge2
    let roots : Fin M.rank → ℝ := fun i => if i.val = 0 then r₀ else r₁
    refine ⟨roots, fun i => by dsimp only [roots]; split_ifs <;> assumption, ?_⟩
    have hprod : (∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i))) =
        (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) := by
      have huniv : (Finset.univ : Finset (Fin M.rank)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
        omega
      rw [huniv, Finset.prod_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      simp [roots]
    rw [hprod, hfac]
    have hZ : M.zPoly = 1 + Polynomial.C (M.zPoly.coeff 1) * Polynomial.X + Polynomial.X ^ 2 := by
      ext k
      have hc2 : M.zPoly.coeff 2 = 1 := by rw [← hr2]; exact M.zPoly_coeff_top
      match k with
      | 0 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp [M.zPoly_coeff_zero]
      | 1 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp
      | 2 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp [hc2]
      | k + 3 =>
        rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow,
          show k + 3 ≠ 0 by omega, show 1 ≠ k + 3 by omega, show k + 3 ≠ 2 by omega, ↓reduceIte]
        ring
    conv_lhs => rw [hZ]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X]
    simp only [eq_intCast]
    ring
  · -- Rank `3`: `Z_M(t) = (t + 1)(t² + (z₁ - 1) t + 1)`, `z₁ ≥ 3`.
    have hz1_ge3 : (3 : ℝ) ≤ (M.zPoly.coeff 1 : ℝ) := by
      have h1 : M.zPoly.coeff 1 = ((M.slice M.botFlat Finset.univ (M.rank - 1)).card : ℤ) :=
        M.zPoly_coeff_one (by omega)
      have h2 := M.rank_le_card_hyperplanes (by omega)
      have h3 : (3 : ℤ) ≤ M.zPoly.coeff 1 := by rw [h1]; exact_mod_cast (by omega : 3 ≤ (M.slice M.botFlat Finset.univ (M.rank - 1)).card)
      exact_mod_cast h3
    obtain ⟨r₁, r₂, hr1', hr2', hfac⟩ := quad_real_factor ((M.zPoly.coeff 1 : ℝ) - 1) (by linarith)
    let roots : Fin M.rank → ℝ := fun i => if i.val = 0 then -1 else if i.val = 1 then r₁ else r₂
    refine ⟨roots, fun i => by dsimp only [roots]; split_ifs <;> linarith, ?_⟩
    have hprod : (∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i))) =
        (Polynomial.X + 1) * ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
      have huniv : (Finset.univ : Finset (Fin M.rank)) =
          insert ⟨0, by omega⟩ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin M.rank)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
        omega
      rw [huniv, Finset.prod_insert (by simp [Fin.ext_iff]),
        Finset.prod_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      simp [roots, map_neg, map_one, sub_neg_eq_add]
    rw [hprod, hfac]
    have hZ : M.zPoly = 1 + Polynomial.C (M.zPoly.coeff 1) * Polynomial.X +
        Polynomial.C (M.zPoly.coeff 1) * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
      ext k
      have hc2 : M.zPoly.coeff 2 = M.zPoly.coeff 1 := by
        have h := M.zPoly_coeff_symm (k := 1) (by omega); rwa [hr3] at h
      have hc3 : M.zPoly.coeff 3 = 1 := by rw [← hr3]; exact M.zPoly_coeff_top
      match k with
      | 0 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp [M.zPoly_coeff_zero]
      | 1 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp
      | 2 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp [hc2]
      | 3 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp [hc3]
      | k + 4 =>
        rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow,
          show k + 4 ≠ 0 by omega, show 1 ≠ k + 4 by omega, show k + 4 ≠ 2 by omega,
          show k + 4 ≠ 3 by omega, ↓reduceIte]
        ring
    conv_lhs => rw [hZ]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, map_sub]
    simp only [eq_intCast, map_one]
    ring
  · -- Rank `4`: `Z_M(t) = (t² + b₁ t + 1)(t² + b₂ t + 1)` with `2 ≤ b₂ ≤ b₁` from `γ₂ ≥ 0` and `Δ₄ ≥ 0`!
    have hz1_ge4 : (4 : ℝ) ≤ (M.zPoly.coeff 1 : ℝ) := by
      have h1 : M.zPoly.coeff 1 = ((M.slice M.botFlat Finset.univ (M.rank - 1)).card : ℤ) :=
        M.zPoly_coeff_one (by omega)
      have h2 := M.rank_le_card_hyperplanes (by omega)
      have h3 : (4 : ℤ) ≤ M.zPoly.coeff 1 := by rw [h1]; exact_mod_cast (by omega : 4 ≤ (M.slice M.botFlat Finset.univ (M.rank - 1)).card)
      exact_mod_cast h3
    have hgamma : (0 : ℝ) ≤ (M.zPoly.coeff 2 : ℝ) - 2 * (M.zPoly.coeff 1 : ℝ) + 2 := by
      have h := M.zPoly_rank4_gamma2_nonneg_proof hr4
      exact_mod_cast h
    have hdisc : (0 : ℝ) ≤ (M.zPoly.coeff 1 : ℝ) ^ 2 - 4 * ((M.zPoly.coeff 2 : ℝ) - 2) := by
      have h := (M.zPoly_rank4_disc_nonneg_proof hr4).1
      exact_mod_cast h
    set z1 : ℝ := (M.zPoly.coeff 1 : ℝ)
    set z2 : ℝ := (M.zPoly.coeff 2 : ℝ)
    set s : ℝ := Real.sqrt (z1 ^ 2 - 4 * (z2 - 2))
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = z1 ^ 2 - 4 * (z2 - 2) := Real.sq_sqrt hdisc
    have hs_le : s ≤ z1 - 4 := by
      have hsq_le : s ^ 2 ≤ (z1 - 4) ^ 2 := by nlinarith
      nlinarith
    set b₁ : ℝ := (z1 + s) / 2
    set b₂ : ℝ := (z1 - s) / 2
    have hb1 : 2 ≤ b₁ := by dsimp only [b₁]; linarith
    have hb2 : 2 ≤ b₂ := by dsimp only [b₂]; linarith
    obtain ⟨r₀, r₁, hr0, hr1, hfac1⟩ := quad_real_factor b₁ hb1
    obtain ⟨r₂, r₃, hr2, hr3, hfac2⟩ := quad_real_factor b₂ hb2
    let roots : Fin M.rank → ℝ := fun i =>
      if i.val = 0 then r₀ else if i.val = 1 then r₁ else if i.val = 2 then r₂ else r₃
    refine ⟨roots, fun i => by dsimp only [roots]; split_ifs <;> assumption, ?_⟩
    have hprod : (∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i))) =
        ((Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁)) *
        ((Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃)) := by
      have huniv : (Finset.univ : Finset (Fin M.rank)) =
          insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin M.rank))) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
        omega
      rw [huniv, Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_insert (by simp [Fin.ext_iff]),
        Finset.prod_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      simp only [roots, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide]
      ring
    rw [hprod, hfac1, hfac2]
    conv_lhs => rw [M.zPoly_eq_of_rank4 hr4]
    have hsum_b : b₁ + b₂ = z1 := by dsimp only [b₁, b₂]; ring
    have hprod_b : b₁ * b₂ + 2 = z2 := by dsimp only [b₁, b₂]; nlinarith
    have hrew :
        (Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + 1) *
          (Polynomial.X ^ 2 + Polynomial.C b₂ * Polynomial.X + 1) =
        1 + Polynomial.C (b₁ + b₂) * Polynomial.X + Polynomial.C (b₁ * b₂ + 2) * Polynomial.X ^ 2 +
          Polynomial.C (b₁ + b₂) * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
      simp only [map_add, map_mul, map_ofNat]; ring
    rw [hrew, hsum_b, hprod_b]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, z1, z2]
    simp only [eq_intCast]

end Helpers

end FinMatroid

/-! ### 2. Calibrations (`U_{2, 3} ⊕ U_{2, 3}` and `U_{4, 5}`) and All 6 Exported Theorems -/

/-- **Calibration 1 (`U_{2, 3} ⊕ U_{2, 3}`):** Sharp equality witness attaining `Δ₄(M) = 0`
with `Z_M(t) = (1 + 3t + t^2)^2 = 1 + 6t + 11t^2 + 6t^3 + t^4`. -/
theorem zPoly_u23_sum_u23_calibration :
    ∃ M : FinMatroid (Fin 6),
      (∀ A : Finset (Fin 6),
        M.rk A = min 2 (A.filter (fun i => i.val < 3)).card +
                 min 2 (A.filter (fun i => 3 ≤ i.val)).card) ∧
      M.IsSimple ∧ M.rank = 4 ∧ M.IsRank4DoubleUniform ∧
      M.zPoly = 1 + 6 * Polynomial.X + 11 * Polynomial.X ^ 2 +
        6 * Polynomial.X ^ 3 + Polynomial.X ^ 4 ∧
      M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = 0 := by
  have hmin_sub : ∀ a b c d : ℕ, c + d = a + b → d ≤ a → d ≤ b →
      min 2 c + min 2 d ≤ min 2 a + min 2 b := by omega
  let M : FinMatroid (Fin 6) :=
    { rk := fun A =>
        min 2 (A.filter (fun i => i.val < 3)).card +
        min 2 (A.filter (fun i => 3 ≤ i.val)).card
      rk_le_card := fun A => by
        have hpart : (A.filter (fun i : Fin 6 => i.val < 3)).card +
            (A.filter (fun i : Fin 6 => 3 ≤ i.val)).card = A.card := by
          have h := Finset.sum_filter_add_sum_filter_not A (fun i : Fin 6 => i.val < 3) (fun _ => 1)
          have hnot : A.filter (fun i : Fin 6 => ¬ i.val < 3) = A.filter (fun i : Fin 6 => 3 ≤ i.val) := by
            ext i; simp only [Finset.mem_filter, not_lt]
          rw [hnot] at h; simpa using h
        omega
      rk_mono := fun A B hAB => by
        have h1 : (A.filter (fun i : Fin 6 => i.val < 3)).card ≤ (B.filter (fun i : Fin 6 => i.val < 3)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hAB)
        have h2 : (A.filter (fun i : Fin 6 => 3 ≤ i.val)).card ≤ (B.filter (fun i : Fin 6 => 3 ≤ i.val)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hAB)
        omega
      rk_submod := fun A B => by
        have hU1 : ((A ∪ B).filter (fun i : Fin 6 => i.val < 3)).card +
            ((A ∩ B).filter (fun i : Fin 6 => i.val < 3)).card =
            (A.filter (fun i : Fin 6 => i.val < 3)).card + (B.filter (fun i : Fin 6 => i.val < 3)).card := by
          have hfi : (A ∩ B).filter (fun i : Fin 6 => i.val < 3) =
              A.filter (fun i : Fin 6 => i.val < 3) ∩ B.filter (fun i : Fin 6 => i.val < 3) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
          rw [Finset.filter_union, hfi, Finset.card_union_add_card_inter]
        have hU2 : ((A ∪ B).filter (fun i : Fin 6 => 3 ≤ i.val)).card +
            ((A ∩ B).filter (fun i : Fin 6 => 3 ≤ i.val)).card =
            (A.filter (fun i : Fin 6 => 3 ≤ i.val)).card + (B.filter (fun i : Fin 6 => 3 ≤ i.val)).card := by
          have hfi : (A ∩ B).filter (fun i : Fin 6 => 3 ≤ i.val) =
              A.filter (fun i : Fin 6 => 3 ≤ i.val) ∩ B.filter (fun i : Fin 6 => 3 ≤ i.val) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
          rw [Finset.filter_union, hfi, Finset.card_union_add_card_inter]
        have hd1a : ((A ∩ B).filter (fun i : Fin 6 => i.val < 3)).card ≤ (A.filter (fun i : Fin 6 => i.val < 3)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
        have hd1b : ((A ∩ B).filter (fun i : Fin 6 => i.val < 3)).card ≤ (B.filter (fun i : Fin 6 => i.val < 3)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)
        have hd2a : ((A ∩ B).filter (fun i : Fin 6 => 3 ≤ i.val)).card ≤ (A.filter (fun i : Fin 6 => 3 ≤ i.val)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
        have hd2b : ((A ∩ B).filter (fun i : Fin 6 => 3 ≤ i.val)).card ≤ (B.filter (fun i : Fin 6 => 3 ≤ i.val)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)
        have s1 := hmin_sub _ _ _ _ hU1 hd1a hd1b
        have s2 := hmin_sub _ _ _ _ hU2 hd2a hd2b
        omega }
  have hS : M.IsSimple := fun A hA => by
    have hpart : (A.filter (fun i : Fin 6 => i.val < 3)).card +
        (A.filter (fun i : Fin 6 => 3 ≤ i.val)).card = A.card := by
      have h := Finset.sum_filter_add_sum_filter_not A (fun i : Fin 6 => i.val < 3) (fun _ => 1)
      have hnot : A.filter (fun i : Fin 6 => ¬ i.val < 3) = A.filter (fun i : Fin 6 => 3 ≤ i.val) := by
        ext i; simp only [Finset.mem_filter, not_lt]
      rw [hnot] at h; simpa using h
    change min 2 _ + min 2 _ = A.card
    omega
  let L₁ : Finset (Fin 6) := Finset.univ.filter (fun i => i.val < 3)
  let L₂ : Finset (Fin 6) := Finset.univ.filter (fun i => 3 ≤ i.val)
  have hL1c : L₁.card = 3 := by decide
  have hL2c : L₂.card = 3 := by decide
  have hrank : M.rank = 4 := by
    change min 2 L₁.card + min 2 L₂.card = 4
    rw [hL1c, hL2c]; rfl
  have hL1_rk : M.rk L₁ = 2 := by
    change min 2 (L₁.filter (fun i => i.val < 3)).card + min 2 (L₁.filter (fun i => 3 ≤ i.val)).card = 2
    have h1 : (L₁.filter (fun i => i.val < 3)).card = 3 := by decide
    have h2 : (L₁.filter (fun i => 3 ≤ i.val)).card = 0 := by decide
    rw [h1, h2]; rfl
  have hL2_rk : M.rk L₂ = 2 := by
    change min 2 (L₂.filter (fun i => i.val < 3)).card + min 2 (L₂.filter (fun i => 3 ≤ i.val)).card = 2
    have h1 : (L₂.filter (fun i => i.val < 3)).card = 0 := by decide
    have h2 : (L₂.filter (fun i => 3 ≤ i.val)).card = 3 := by decide
    rw [h1, h2]; rfl
  have hL1_flat : M.IsFlat L₁ := fun x hx => by
    have hx3 : 3 ≤ x.val := by simp [L₁] at hx; exact hx
    rw [hL1_rk]
    change 2 < min 2 ((insert x L₁).filter (fun i => i.val < 3)).card +
        min 2 ((insert x L₁).filter (fun i => 3 ≤ i.val)).card
    have h1 : 2 ≤ ((insert x L₁).filter (fun i => i.val < 3)).card := by
      have : L₁ ⊆ (insert x L₁).filter (fun i => i.val < 3) := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hy, (Finset.mem_filter.mp hy).2⟩
      have := Finset.card_le_card this; omega
    have h2 : 1 ≤ ((insert x L₁).filter (fun i => 3 ≤ i.val)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hx3⟩⟩
    omega
  have hL2_flat : M.IsFlat L₂ := fun x hx => by
    have hx3 : x.val < 3 := by simp [L₂] at hx; exact hx
    rw [hL2_rk]
    change 2 < min 2 ((insert x L₂).filter (fun i => i.val < 3)).card +
        min 2 ((insert x L₂).filter (fun i => 3 ≤ i.val)).card
    have h1 : 1 ≤ ((insert x L₂).filter (fun i => i.val < 3)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hx3⟩⟩
    have h2 : 2 ≤ ((insert x L₂).filter (fun i => 3 ≤ i.val)).card := by
      have : L₂ ⊆ (insert x L₂).filter (fun i => 3 ≤ i.val) := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hy, (Finset.mem_filter.mp hy).2⟩
      have := Finset.card_le_card this; omega
    omega
  have hinter : L₁ ∩ L₂ = ∅ := by decide
  have hunion : L₁ ∪ L₂ = Finset.univ := by decide
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have hdu : M.IsRank4DoubleUniform := by
    refine ⟨L₁, L₂, hL1_flat, hL2_flat, hL1_rk, hL2_rk, by rw [hbot, hinter], hunion, ?_⟩
    have hcnt : ∀ L : Finset (Fin 6), M.IsFlat L →
        (M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L)).card = L.card := fun L hL => by
      have heq : M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L) = M.slice M.botFlat L 1 := by
        ext P; simp only [Finset.mem_filter, FinMatroid.mem_flats_iff, FinMatroid.mem_slice_iff,
          hbot, M.rk_empty, zero_add, Finset.empty_subset, true_and]; tauto
      rw [heq, M.slice_bot_one_card_of_isSimple hS L hL]
    rw [hcnt L₁ hL1_flat, hcnt L₂ hL2_flat, hL1c, hL2c]
  have hform := M.disc_double_uniform_formula hS hrank hL1_flat hL2_flat hL1_rk hL2_rk hinter hunion
  have hz1 : M.zPoly.coeff 1 = 6 := by rw [hform.2.2.1, hL1c, hL2c]; norm_num
  have hz2 : M.zPoly.coeff 2 = 11 := by rw [hform.2.2.2.1, hL1c, hL2c]; norm_num
  have hZ : M.zPoly = 1 + 6 * Polynomial.X + 11 * Polynomial.X ^ 2 +
      6 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [M.zPoly_eq_of_rank4 hrank, hz1, hz2]
    simp only [map_ofNat]
  refine ⟨M, fun _ => rfl, hS, hrank, hdu, hZ, by rw [hz1, hz2]; norm_num⟩

/-- **Calibration 2 (`U_{4, 5}`):** Connected rank-4 calibration witness with
`Z_{U_{4, 5}}(t) = 1 + 10t + 20t^2 + 10t^3 + t^4` and `Δ₄ = 28`. -/
theorem zPoly_u45_calibration :
    ∃ M : FinMatroid (Fin 5),
      (∀ A : Finset (Fin 5), M.rk A = min 4 A.card) ∧
      M.IsSimple ∧ M.IsConnected ∧ M.rank = 4 ∧
      M.zPoly = 1 + 10 * Polynomial.X + 20 * Polynomial.X ^ 2 +
        10 * Polynomial.X ^ 3 + Polynomial.X ^ 4 ∧
      M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = 28 := by
  let M : FinMatroid (Fin 5) :=
    { rk := fun A => min 4 A.card
      rk_le_card := fun A => Nat.min_le_right 4 A.card
      rk_mono := fun A B hAB => by have := Finset.card_le_card hAB; omega
      rk_submod := fun A B => by
        have h := Finset.card_union_add_card_inter A B
        have h1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
        omega }
  have hS : M.IsSimple := fun A hA => by change min 4 A.card = A.card; omega
  have hrank : M.rank = 4 := by change min 4 (Finset.univ : Finset (Fin 5)).card = 4; decide
  have hconn : M.IsConnected := fun A hA1 hAc1 => by
    have hc : A.card + Aᶜ.card = 5 := by
      have h := Finset.card_compl_add_card A
      rw [Fintype.card_fin] at h
      omega
    change 4 + 1 ≤ min 4 A.card + min 4 Aᶜ.card
    omega
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have hL2 : M.slice M.botFlat Finset.univ 2 = (Finset.univ : Finset (Fin 5)).powersetCard 2 := by
    ext L
    simp only [FinMatroid.mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.empty_subset,
      Finset.subset_univ, true_and, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, h2⟩; change min 4 L.card = 2 at h2; omega
    · intro hc
      refine ⟨fun x hx => ?_, by change min 4 L.card = 2; omega⟩
      change min 4 L.card < min 4 (insert x L).card
      rw [Finset.card_insert_of_notMem hx, hc]; omega
  have hL3 : M.slice M.botFlat Finset.univ 3 = (Finset.univ : Finset (Fin 5)).powersetCard 3 := by
    ext H
    simp only [FinMatroid.mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.empty_subset,
      Finset.subset_univ, true_and, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, h3⟩; change min 4 H.card = 3 at h3; omega
    · intro hc
      refine ⟨fun x hx => ?_, by change min 4 H.card = 3; omega⟩
      change min 4 H.card < min 4 (insert x H).card
      rw [Finset.card_insert_of_notMem hx, hc]; omega
  have hz1 : M.zPoly.coeff 1 = 10 := by
    rw [M.z1_eq_W3_of_isSimple hS hrank, hL3, Finset.card_powersetCard]; decide
  have hz2 : M.zPoly.coeff 2 = 20 := by
    rw [M.z2_eq_f13_sub_lines_of_isSimple hS hrank, hL3, hL2]
    have hs3 : ∑ H ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, (H.card : ℤ) = 30 := by
      calc ∑ H ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, (H.card : ℤ)
            = ∑ _H ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, (3 : ℤ) :=
              Finset.sum_congr rfl fun H hH => by rw [(Finset.mem_powersetCard.mp hH).2]; norm_num
        _ = 30 := by rw [Finset.sum_const, Finset.card_powersetCard]; decide
    have hs2 : ∑ L ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, ((L.card : ℤ) - 1) = 10 := by
      calc ∑ L ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, ((L.card : ℤ) - 1)
            = ∑ _L ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, (1 : ℤ) :=
              Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_powersetCard.mp hL).2]; norm_num
        _ = 10 := by rw [Finset.sum_const, Finset.card_powersetCard]; decide
    rw [hs3, hs2]; norm_num
  have hZ : M.zPoly = 1 + 10 * Polynomial.X + 20 * Polynomial.X ^ 2 +
      10 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [M.zPoly_eq_of_rank4 hrank, hz1, hz2]
    simp only [map_ofNat]
  refine ⟨M, fun _ => rfl, hS, hconn, hrank, hZ, by rw [hz1, hz2]; norm_num⟩

/-- **Lemma 4.1 (Rank-3 Disjoint Line-Pair Lower Bound):** For every simple rank-3 matroid
`N ≇ U_{3, 4}`, the number `p₁(N)` of disjoint line pairs satisfies `p₁(N) ≥ 2(W₂(N) - W₁(N))`. -/
theorem rank3_p1_ge_two_excess :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (N : FinMatroid α),
      N.IsSimple → N.rank = 3 →
      ¬ (Fintype.card α = 4 ∧ ∀ A : Finset α, N.rk A = min 3 A.card) →
      2 * ((N.flats.filter (fun L => N.rk L = 2)).card : ℤ) -
        2 * ((N.flats.filter (fun P => N.rk P = 1)).card : ℤ) ≤
        (N.disjointLinePairs : ℤ) :=
  fun N hS hr hnot => N.rank3_p1_ge_two_excess_proof hS hr hnot

/-- **Proposition 3.2 (Elementary Rank-4 `γ`-Positivity):** For every finite matroid `M` of
rank `4`, `γ₂(M) = z₂(M) - 2 z₁(M) + 2 ≥ 0`. -/
theorem zPoly_rank4_gamma2_nonneg :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank = 4 →
      0 ≤ M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 :=
  fun M hr => M.zPoly_rank4_gamma2_nonneg_proof hr

/-- **Main Discriminant Theorem (Rank `4`):** For every finite matroid `M` of rank `4`,
`Δ₄(M) = z₁(M)² - 4(z₂(M) - 2) ≥ 0`, with `Δ₄(M) = 0 ↔ M.IsRank4DoubleUniform`
(`si(M) ≅ U_{2, a} ⊕ U_{2, a}`), and `Δ₄(M) ≥ 8` whenever `M` is connected. -/
theorem zPoly_rank4_disc_nonneg :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank = 4 →
      0 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) ∧
      (M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = 0 ↔ M.IsRank4DoubleUniform) ∧
      (M.IsConnected → 8 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2)) :=
  fun M hr => M.zPoly_rank4_disc_nonneg_proof hr

/-- **Main Theorem (Real-Rootedness of `Z_M(t)` in Rank `≤ 4`):** For every finite matroid `M`
of rank `r ≤ 4`, `Z_M(t)` splits completely over `ℝ` into `r` linear factors with strictly
negative real roots. -/
theorem zPoly_realRooted_of_rank_le_four :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank ≤ 4 →
      ∃ roots : Fin M.rank → ℝ,
        (∀ i : Fin M.rank, roots i < 0) ∧
        M.zPoly.map (Int.castRingHom ℝ) =
          ∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i)) :=
  fun M hr => M.zPoly_realRooted_of_rank_le_four_proof hr

end ZmRank4RealRoots
