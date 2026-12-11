-- Prove2me | Theorems.hex_ac.hex_4d.Thm_Airr_911T00_hyp_path_n6_th1_gt2
-- name    : Airr_911T00.hyp_path_n6_th1_gt2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:45:25.667807+00:00
-- url     : https://prove2.me/theorems/ac4d58ff-8a29-5f28-afa5-db6e2694d0c0
-- title:
--   Hyp path n6 th1 gt2 (ARR-2026-6BQNHPEHCF911T00)
-- statement:
--   Formalized theorem `Airr_911T00.hyp_path_n6_th1_gt2` from **Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube-Path Cones** (`ARR-2026-6BQNHPEHCF911T00`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubePathConesSNFCore.lean` (`ARR-2026-6BQNHPEHCF911T00`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube", AIRR.SCIENCE record ARR-2026-6BQNHPEHCF911T00, https://airr.science/papers/ARR-2026-6BQNHPEHCF911T00/ (DOI: 10.5281/zenodo.24967525) — src/lean/HypercubePathConesSNFCore.lean#L238-L266

theorem Airr_911T00.hyp_path_n6_th1_gt2 (d : Nat) (hd : 3 ≤ d) :
    2 * (d * d * d + 4 * d * d - 4 * d - 8) < 2 ^ (d + 2) * (d * d + 2 * d - 6) := by sorry
