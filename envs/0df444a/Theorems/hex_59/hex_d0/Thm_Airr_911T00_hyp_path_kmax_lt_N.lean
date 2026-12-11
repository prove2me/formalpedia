-- Prove2me | Theorems.hex_59.hex_d0.Thm_Airr_911T00_hyp_path_kmax_lt_N
-- name    : Airr_911T00.hyp_path_kmax_lt_N
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:44:36.124169+00:00
-- url     : https://prove2.me/theorems/59d0d1ff-b118-5c5d-9640-e1dfb51babfa
-- title:
--   Hyp path kmax lt N (ARR-2026-6BQNHPEHCF911T00)
-- statement:
--   Formalized theorem `Airr_911T00.hyp_path_kmax_lt_N` from **Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube-Path Cones** (`ARR-2026-6BQNHPEHCF911T00`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubePathConesSNFCore.lean` (`ARR-2026-6BQNHPEHCF911T00`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube", AIRR.SCIENCE record ARR-2026-6BQNHPEHCF911T00, https://airr.science/papers/ARR-2026-6BQNHPEHCF911T00/ (DOI: 10.5281/zenodo.24967525) — src/lean/HypercubePathConesSNFCore.lean#L57-L61

theorem Airr_911T00.hyp_path_kmax_lt_N (d n : Nat) (hd : 2 ≤ d) (hn : 3 ≤ n) :
    3 * d + 2 < 2 ^ d * n := by sorry
