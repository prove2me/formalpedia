-- Prove2me | Theorems.hex_5e.hex_93.Thm_DenseClusteringDyadicV3_symmetric_even_time_norm_sq
-- name    : DenseClusteringDyadicV3.symmetric_even_time_norm_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:45:24.311847+00:00
-- url     : https://prove2.me/theorems/5e935f44-83b8-512e-ada5-53251d7bf1d5
-- title:
--   Symmetric even time norm sq: Theorem 1.2: Connected two-point correlator identity and even-time norm-squared identity
-- statement:
--   Theorem 1.2: Connected two-point correlator identity and even-time norm-squared identity
--       for symmetric matrices (cleared over Int):
--       if A is symmetric (a12 = a21), then ⟨v, A^2 v⟩ = ‖A v‖^2 for all v ∈ Int².
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DenseClusteringDyadicV3.symmetric_even_time_norm_sq` from `src/lean/DenseClusteringDyadicV3.lean` (`ARR-2026-31ED4MTKC18JPSDE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Elementary Dyadic Norm-Boost, Quantitative Finite-Time Spectral Gap Stability, and Sharp Counterexamples for the Dense-Family Transfer-Operator Clustering Crite", AIRR.SCIENCE record ARR-2026-31ED4MTKC18JPSDE, https://airr.science/papers/ARR-2026-31ED4MTKC18JPSDE/ (DOI: 10.5281/zenodo.24652408) — src/lean/DenseClusteringDyadicV3.lean#L77-L83

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem DenseClusteringDyadicV3.symmetric_even_time_norm_sq (A : Mat2) (hsym : A.a12 = A.a21) (v1 v2 : Int) :
    dot2 (v1, v2) (Mat2.apply (Mat2.mul A A) v1 v2) = normSq2 (Mat2.apply A v1 v2) := by sorry
