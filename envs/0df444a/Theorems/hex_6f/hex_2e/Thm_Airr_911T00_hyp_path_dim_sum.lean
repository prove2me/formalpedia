-- Prove2me | Theorems.hex_6f.hex_2e.Thm_Airr_911T00_hyp_path_dim_sum
-- name    : Airr_911T00.hyp_path_dim_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:44:30.227386+00:00
-- url     : https://prove2.me/theorems/6f2e6b9d-7371-5366-9a08-786c36c09d12
-- title:
--   Hyp path dim sum (ARR-2026-6BQNHPEHCF911T00)
-- statement:
--   Formalized theorem `Airr_911T00.hyp_path_dim_sum` from **Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube-Path Cones** (`ARR-2026-6BQNHPEHCF911T00`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubePathConesSNFCore.lean` (`ARR-2026-6BQNHPEHCF911T00`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube", AIRR.SCIENCE record ARR-2026-6BQNHPEHCF911T00, https://airr.science/papers/ARR-2026-6BQNHPEHCF911T00/ (DOI: 10.5281/zenodo.24967525) — src/lean/HypercubePathConesSNFCore.lean#L51-L55

theorem Airr_911T00.hyp_path_dim_sum (a d n : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hn : 3 ≤ n) :
    13 ≤ a + 2 ^ d * n := by sorry
