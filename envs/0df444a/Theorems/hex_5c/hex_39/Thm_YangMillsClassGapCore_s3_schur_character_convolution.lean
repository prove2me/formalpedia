-- Prove2me | Theorems.hex_5c.hex_39.Thm_YangMillsClassGapCore_s3_schur_character_convolution
-- name    : YangMillsClassGapCore.s3_schur_character_convolution
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:28:41.806166+00:00
-- url     : https://prove2.me/theorems/5c39b962-7c6c-5012-949b-5b376f00c58c
-- title:
--   S3 schur character convolution: Exact Schur character convolution on `S_3`:
-- statement:
--   Exact Schur character convolution on `S_3`:
--   `d_i · ∑_{u ∈ S_3} χ_i(A u) χ_j(u⁻¹ B) = 6 δ_{ij} χ_i(A B)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.s3_schur_character_convolution` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L578-L583

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.s3_schur_character_convolution (i j : S3Irrep) (A B : S3) :
    s3Dim i * sumS3 (fun u => s3Chi i (s3Mul A u) * s3Chi j (s3Mul (s3Inv u) B))
      = if i = j then 6 * s3Chi i (s3Mul A B) else 0 := by sorry
