-- Prove2me | Theorems.hex_7e.hex_03.Thm_Airr_911T00_three_d_plus_2_lt_3pow2
-- name    : Airr_911T00.three_d_plus_2_lt_3pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:43:41.830257+00:00
-- url     : https://prove2.me/theorems/7e03951a-cf5b-579a-8fe3-06e1bea44a1a
-- title:
--   Three d plus 2 lt 3pow2 (ARR-2026-6BQNHPEHCF911T00)
-- statement:
--   Formalized theorem `Airr_911T00.three_d_plus_2_lt_3pow2` from **Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube-Path Cones** (`ARR-2026-6BQNHPEHCF911T00`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubePathConesSNFCore.lean` (`ARR-2026-6BQNHPEHCF911T00`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube", AIRR.SCIENCE record ARR-2026-6BQNHPEHCF911T00, https://airr.science/papers/ARR-2026-6BQNHPEHCF911T00/ (DOI: 10.5281/zenodo.24967525) — src/lean/HypercubePathConesSNFCore.lean#L24-L34

theorem Airr_911T00.three_d_plus_2_lt_3pow2 (d : Nat) (hd : 2 ≤ d) : 3 * d + 2 < 2 ^ d * 3 := by sorry
