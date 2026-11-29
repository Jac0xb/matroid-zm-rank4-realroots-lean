# Real-Rootedness of Matroid $Z$-Polynomials for All Finite Matroids of Rank $\le 4$

Mixed-origin, Hodge-theory-free Lean 4 (`v4.35.0` + Mathlib) formalization proving that the $Z$-polynomial $Z_M(t)$ is real-rooted (with all roots strictly negative) for every finite matroid $M$ of rank $\le 4$ (companion to [`matroid-zm-rank5-realroots-lean`](https://github.com/Jac0xb/matroid-zm-rank5-realroots-lean)). Independently gives an elementary proof of rank-$4$ $\gamma$-positivity $\gamma_2(M) \ge 0$ (established in general via intersection cohomology by Ferroni–Matherne–Stevens–Vecchi, 2024), together with original proofs of the rank-$3$ disjoint line-pair bound $p_1(N) \ge 2(W_2(N) - W_1(N))$ for simple rank-$3$ $N \not\cong U_{3,4}$, the sharp rank-$4$ discriminant bound $\Delta_4(M) = z_1(M)^2 - 4(z_2(M) - 2) \ge 0$ (with equality characterization and $\Delta_4(M) \ge 8$ for connected matroids), and complete real-rootedness in rank $\le 4$.

*Priority and ancillary checks:* Novelty is stated relative to the cited papers; broader priority across the wider literature is left open. Elementary example checks on $U_{2,3} \oplus U_{2,3}$ and $U_{4,5}$ are retained as ancillary checks in `Solution` modules rather than selected theorems in `comparator.json`.

## Exported Theorems (`Challenge.lean`)

- `ZmRank4RealRoots.rank3_p1_ge_two_excess`
- `ZmRank4RealRoots.zPoly_rank4_gamma2_nonneg`
- `ZmRank4RealRoots.zPoly_rank4_disc_nonneg`
- `ZmRank4RealRoots.zPoly_realRooted_of_rank_le_four`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Local pre-submission checks:** Built locally with `lake build` and checked locally with `lake comparator --config comparator.json --paranoid` prior to submission. Authoritative server-side build, warning, and kernel verification outputs for this commit are recorded in Palomar's mechanical verification report.
- **Axiom Hygiene:** No `sorry`, `native_decide`, or custom axioms in `Solution` modules; `comparator.json` restricts all compared theorems strictly to the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*, Adv. Math. **299** (2016), 36–70, [arXiv:1412.7408](https://arxiv.org/abs/1412.7408).
- N. Proudfoot, Y. Xu, and B. Young, *The Z-polynomial of a matroid*, Electron. J. Combin. **25**(1) (2018), #P1.26, [arXiv:1706.05575](https://arxiv.org/abs/1706.05575).
- T. Braden, J. Huh, J. P. Matherne, N. Proudfoot, and B. Wang, *Singular Hodge theory for combinatorial geometries*, J. Amer. Math. Soc., [arXiv:2010.06088](https://arxiv.org/abs/2010.06088).
- L. Ferroni, J. P. Matherne, M. Stevens, and L. Vecchi, *Hilbert–Poincaré series of matroid Chow rings and intersection cohomology*, Adv. Math. **449** (2024), 109733, [arXiv:2212.03190](https://arxiv.org/abs/2212.03190).
- M. H. Y. Xie and P. B. Zhang, *Real-rootedness of the Z-polynomials of sparse paving matroids and strict interlacing for uniform matroids*, [arXiv:2609.07636](https://arxiv.org/abs/2609.07636) (2026).
- J. N. Eberhardt, *Condensed configurations and valuative matroid invariants*, [arXiv:2609.20903](https://arxiv.org/abs/2609.20903) (2026).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
