# Real-Rootedness of Matroid $Z$-Polynomials for All Finite Matroids of Rank $\le 4$

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving that the $Z$-polynomial $Z_M(t)$ is real-rooted for every finite matroid $M$ of rank $\le 4$ (companion to [`matroid-zm-rank5-realroots-lean`](https://github.com/Jac0xb/matroid-zm-rank5-realroots-lean)).

## Exported Theorems (`Challenge.lean`)

- `ZmRank4RealRoots.zPoly_u23_sum_u23_calibration`
- `ZmRank4RealRoots.zPoly_u45_calibration`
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

- N. Proudfoot, Y. Xu, and B. Young, *The Z-polynomial of a matroid*, Electron. J. Combin. **25**(1) (2018), #P1.26, [arXiv:1706.05575](https://arxiv.org/abs/1706.05575).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
