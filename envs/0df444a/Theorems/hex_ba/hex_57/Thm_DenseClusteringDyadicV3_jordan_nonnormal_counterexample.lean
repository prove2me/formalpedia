-- Prove2me | Theorems.hex_ba.hex_57.Thm_DenseClusteringDyadicV3_jordan_nonnormal_counterexample
-- name    : DenseClusteringDyadicV3.jordan_nonnormal_counterexample
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:46:11.300449+00:00
-- url     : https://prove2.me/theorems/ba5721b4-32e1-5402-844d-2c29a31a0e9b
-- title:
--   Jordan nonnormal counterexample: Theorem 3.1: Non-normal Jordan obstruction (self-adjointness is essential)
-- statement:
--   Theorem 3.1: Non-normal Jordan obstruction (self-adjointness is essential).
--       For J = [[0, M], [0, 0]], J^2 = 0 identically (so every vector decays at rate r = 0
--       for all n ≥ 2), yet ‖J e₂‖^2 = M^2 can be arbitrarily large!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DenseClusteringDyadicV3.jordan_nonnormal_counterexample` from `src/lean/DenseClusteringDyadicV3.lean` (`ARR-2026-31ED4MTKC18JPSDE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Elementary Dyadic Norm-Boost, Quantitative Finite-Time Spectral Gap Stability, and Sharp Counterexamples for the Dense-Family Transfer-Operator Clustering Crite", AIRR.SCIENCE record ARR-2026-31ED4MTKC18JPSDE, https://airr.science/papers/ARR-2026-31ED4MTKC18JPSDE/ (DOI: 10.5281/zenodo.24652408) — src/lean/DenseClusteringDyadicV3.lean#L348-L358

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem DenseClusteringDyadicV3.jordan_nonnormal_counterexample (M : Int) (hM : 0 < M) :
    let J : Mat2 := ⟨0, M, 0, 0⟩
    (Mat2.mul J J = ⟨0, 0, 0, 0⟩) ∧
    (normSq2 (Mat2.apply J 0 1) = M * M) ∧
    (0 < M * M) := by sorry
