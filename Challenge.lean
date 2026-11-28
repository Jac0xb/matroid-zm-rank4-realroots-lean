module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

/-!
# Real-Rootedness of Matroid `Z`-Polynomials in Rank `≤ 4`

This challenge uses the exact same `FinMatroid`, lattice-of-flats, Möbius function, characteristic
polynomial, Kazhdan–Lusztig polynomial `P_M(t)` (Elias–Proudfoot–Wakefield 2016), and
`Z`-polynomial `Z_M(t)` (Proudfoot–Xu–Young 2018) definitions as `ZmRank5` and `ZmRank6`.

It states:
1. Calibrations on `U_{2, 3} ⊕ U_{2, 3}` (`Δ₄ = 0`, exact double roots) and `U_{4, 5}` (`Δ₄ = 28`).
2. Rank-3 disjoint line-pair lower bound `p₁(N) ≥ 2(W₂(N) - W₁(N))` for all simple rank-3 `N ≇ U_{3, 4}`.
3. Elementary rank-4 `γ`-positivity `γ₂(M) = z₂(M) - 2 z₁(M) + 2 ≥ 0`.
4. Sharp rank-4 discriminant bound `Δ₄(M) = z₁(M)² - 4(z₂(M) - 2) ≥ 0`, with exact equality
   characterization `Δ₄(M) = 0 ↔ si(M) ≅ U_{2, a} ⊕ U_{2, a}` and `Δ₄(M) ≥ 8` for connected `M`.
5. Complete real-rootedness (with all roots strictly negative) of `Z_M(t)` for every finite
   matroid `M` of rank `≤ 4`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank4RealRoots

/-- A finite matroid on a finite ground set `α`, specified by the three standard Whitney–Oxley
rank axioms. -/
structure FinMatroid (α : Type*) [Fintype α] [DecidableEq α] where
  /-- The rank function on subsets of the ground set. -/
  rk : Finset α → ℕ
  /-- Subcardinality: the rank of any subset is at most its cardinality. -/
  rk_le_card : ∀ A : Finset α, rk A ≤ A.card
  /-- Monotonicity: larger subsets have at least as large rank. -/
  rk_mono : ∀ ⦃A B : Finset α⦄, A ⊆ B → rk A ≤ rk B
  /-- Submodularity: `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`. -/
  rk_submod : ∀ A B : Finset α, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

namespace FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The rank of the matroid `M`. -/
def rank (M : FinMatroid α) : ℕ := M.rk Finset.univ

/-- A finite matroid is simple iff it has no loops and no parallel elements (equivalently,
every subset of cardinality at most 2 has rank equal to its cardinality). -/
def IsSimple (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, A.card ≤ 2 → M.rk A = A.card

/-- Standard Tutte 2-connectivity (matroid connectedness): `M` has no 1-separation. -/
def IsConnected (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, 1 ≤ A.card → 1 ≤ Aᶜ.card → M.rank + 1 ≤ M.rk A + M.rk Aᶜ

/-- A subset `F` is a flat (closed set) of `M` iff adding any element outside `F` strictly
increases its rank. -/
def IsFlat (M : FinMatroid α) (F : Finset α) : Prop :=
  ∀ x : α, x ∉ F → M.rk F < M.rk (insert x F)

/-- The finite set of all flats of `M`. -/
noncomputable def flats (M : FinMatroid α) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter M.IsFlat

/-- The bottom flat of `M` (the set of loops; empty when `M` is simple). -/
noncomputable def botFlat (M : FinMatroid α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => M.rk {x} = 0)

/-- The closed interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def interval (M : FinMatroid α) (F G : Finset α) : Finset (Finset α) :=
  M.flats.filter (fun H => F ⊆ H ∧ H ⊆ G)

/-- The Möbius function `μ(F, G)` on the lattice of flats of `M`, defined by the standard
poset recursion `∑_{F ≤ H ≤ G} μ(F, H) = δ_{F, G}`. -/
noncomputable def mu (M : FinMatroid α) (F G : Finset α) : ℤ :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else - ∑ H ∈ (M.interval F G).erase G,
      if M.rk H - M.rk F < M.rk G - M.rk F then mu M F H else 0
  else 0
termination_by M.rk G - M.rk F

/-- The characteristic polynomial `χ_{[F, G]}(t) = ∑_{H ∈ [F, G]} μ(F, H) t^{rk(G) - rk(H)}`
of the interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def charPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  ∑ H ∈ M.interval F G, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H)

/-- Truncate a polynomial to its terms of degree strictly less than `n`. -/
noncomputable def lowTrunc (n : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range n, Polynomial.C (p.coeff k) * Polynomial.X ^ k

/-- The Kazhdan–Lusztig polynomial `P_{[F, G]}(t)` (Elias–Proudfoot–Wakefield 2016). -/
noncomputable def klPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else
      let rhs : ℤ[X] :=
        ∑ H ∈ (M.interval F G).erase F,
          if M.rk G - M.rk H < M.rk G - M.rk F then
            M.charPoly F H * klPoly M H G
          else 0;
      - lowTrunc ((M.rk G - M.rk F + 1) / 2) rhs
  else 0
termination_by M.rk G - M.rk F

/-- The `Z`-polynomial `Z_M(t) = ∑_{F ∈ L(M)} t^{rk(F)} P_{M/F}(t)` (Proudfoot–Xu–Young 2018). -/
noncomputable def zPoly (M : FinMatroid α) : ℤ[X] :=
  ∑ F ∈ M.interval M.botFlat Finset.univ,
    Polynomial.X ^ (M.rk F - M.rk M.botFlat) * M.klPoly F Finset.univ

/-- Number `p₁(N)` of unordered pairs of disjoint lines (rank-2 flats) in a matroid `N`. -/
noncomputable def disjointLinePairs (N : FinMatroid α) : ℕ := by
  classical
  exact (((N.flats.filter (fun L => N.rk L = 2)).powersetCard 2).filter
    (fun e => ∀ x : α, ¬ ∀ L ∈ e, x ∈ L)).card

/-- A rank-4 matroid `M` has simplification isomorphic to `U_{2, a} ⊕ U_{2, a}` (for some `a ≥ 2`)
iff `Finset.univ` is the union of two rank-2 flats `L₁, L₂` meeting only at `M.botFlat` and
containing the same number of rank-1 flats (points of the simplification). -/
noncomputable def IsRank4DoubleUniform (M : FinMatroid α) : Prop :=
  ∃ L₁ L₂ : Finset α,
    M.IsFlat L₁ ∧ M.IsFlat L₂ ∧
    M.rk L₁ = 2 ∧ M.rk L₂ = 2 ∧
    L₁ ∩ L₂ = M.botFlat ∧ L₁ ∪ L₂ = Finset.univ ∧
    (M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L₁)).card =
      (M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L₂)).card

end FinMatroid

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
  sorry

/-- **Calibration 2 (`U_{4, 5}`):** Connected rank-4 calibration witness with
`Z_{U_{4, 5}}(t) = 1 + 10t + 20t^2 + 10t^3 + t^4` and `Δ₄ = 28`. -/
theorem zPoly_u45_calibration :
    ∃ M : FinMatroid (Fin 5),
      (∀ A : Finset (Fin 5), M.rk A = min 4 A.card) ∧
      M.IsSimple ∧ M.IsConnected ∧ M.rank = 4 ∧
      M.zPoly = 1 + 10 * Polynomial.X + 20 * Polynomial.X ^ 2 +
        10 * Polynomial.X ^ 3 + Polynomial.X ^ 4 ∧
      M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = 28 := by
  sorry

/-- **Lemma 4.1 (Rank-3 Disjoint Line-Pair Lower Bound):** For every simple rank-3 matroid
`N ≇ U_{3, 4}`, the number `p₁(N)` of disjoint line pairs satisfies `p₁(N) ≥ 2(W₂(N) - W₁(N))`. -/
theorem rank3_p1_ge_two_excess :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (N : FinMatroid α),
      N.IsSimple → N.rank = 3 →
      ¬ (Fintype.card α = 4 ∧ ∀ A : Finset α, N.rk A = min 3 A.card) →
      2 * ((N.flats.filter (fun L => N.rk L = 2)).card : ℤ) -
        2 * ((N.flats.filter (fun P => N.rk P = 1)).card : ℤ) ≤
        (N.disjointLinePairs : ℤ) := by
  sorry

/-- **Proposition 3.2 (Elementary Rank-4 `γ`-Positivity):** For every finite matroid `M` of
rank `4`, `γ₂(M) = z₂(M) - 2 z₁(M) + 2 ≥ 0`. -/
theorem zPoly_rank4_gamma2_nonneg :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank = 4 →
      0 ≤ M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 := by
  sorry

/-- **Main Discriminant Theorem (Rank `4`):** For every finite matroid `M` of rank `4`,
`Δ₄(M) = z₁(M)² - 4(z₂(M) - 2) ≥ 0`, with `Δ₄(M) = 0 ↔ M.IsRank4DoubleUniform`
(`si(M) ≅ U_{2, a} ⊕ U_{2, a}`), and `Δ₄(M) ≥ 8` whenever `M` is connected. -/
theorem zPoly_rank4_disc_nonneg :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank = 4 →
      0 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) ∧
      (M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = 0 ↔ M.IsRank4DoubleUniform) ∧
      (M.IsConnected → 8 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2)) := by
  sorry

/-- **Main Theorem (Real-Rootedness of `Z_M(t)` in Rank `≤ 4`):** For every finite matroid `M`
of rank `r ≤ 4`, `Z_M(t)` splits completely over `ℝ` into `r` linear factors with strictly
negative real roots. -/
theorem zPoly_realRooted_of_rank_le_four :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank ≤ 4 →
      ∃ roots : Fin M.rank → ℝ,
        (∀ i : Fin M.rank, roots i < 0) ∧
        M.zPoly.map (Int.castRingHom ℝ) =
          ∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i)) := by
  sorry

end ZmRank4RealRoots
