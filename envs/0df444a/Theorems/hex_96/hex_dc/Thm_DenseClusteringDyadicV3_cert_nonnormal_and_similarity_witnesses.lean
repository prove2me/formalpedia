-- Prove2me | Theorems.hex_96.hex_dc.Thm_DenseClusteringDyadicV3_cert_nonnormal_and_similarity_witnesses
-- name    : DenseClusteringDyadicV3.cert_nonnormal_and_similarity_witnesses
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:46:51.649463+00:00
-- url     : https://prove2.me/theorems/96dc31c6-5a03-5823-86c2-d8a13cff2b6d
-- title:
--   Cert nonnormal and similarity witnesses: Certificate C2: Concrete non-normal Jordan, shear, and sharp equality witnesses (evaluated on Mat2)
-- statement:
--   Certificate C2: Concrete non-normal Jordan, shear, and sharp equality witnesses (evaluated on Mat2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DenseClusteringDyadicV3.cert_nonnormal_and_similarity_witnesses` from `src/lean/DenseClusteringDyadicV3.lean` (`ARR-2026-31ED4MTKC18JPSDE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Elementary Dyadic Norm-Boost, Quantitative Finite-Time Spectral Gap Stability, and Sharp Counterexamples for the Dense-Family Transfer-Operator Clustering Crite", AIRR.SCIENCE record ARR-2026-31ED4MTKC18JPSDE, https://airr.science/papers/ARR-2026-31ED4MTKC18JPSDE/ (DOI: 10.5281/zenodo.24652408) — src/lean/DenseClusteringDyadicV3.lean#L454-L466

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem DenseClusteringDyadicV3.cert_nonnormal_and_similarity_witnesses :
    let J : Mat2 := ⟨0, 1000, 0, 0⟩
    let A : Mat2 := ⟨1, 10, 0, 1⟩
    let Ainv : Mat2 := ⟨1, -10, 0, 1⟩
    let D : Mat2 := ⟨1, 0, 0, -1⟩
    let S_shear := Mat2.mul (Mat2.mul A D) Ainv
    let S_eq : Mat2 := ⟨0, 25, 1, 0⟩
    (Mat2.mul J J = ⟨0, 0, 0, 0⟩) ∧
    (normSq2 (Mat2.apply J 0 1) = 1000000) ∧
    (normSq2 (Mat2.apply S_shear 0 1) = 401) ∧
    (normSq2 (Mat2.apply S_eq 0 1) = 625) := by sorry
