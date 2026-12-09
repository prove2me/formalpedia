-- Prove2me | Theorems.hex_63.hex_2e.Thm_YangMillsClassGapCore_s3_orbital_character_product
-- name    : YangMillsClassGapCore.s3_orbital_character_product
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:28:36.146764+00:00
-- url     : https://prove2.me/theorems/632e91be-49bb-501e-a723-87c6c4c8ab39
-- title:
--   S3 orbital character product: Exact Lemma 2.1 (orbital character product) on non-abelian `S_3`:
-- statement:
--   Exact Lemma 2.1 (orbital character product) on non-abelian `S_3`:
--   `d_i · ∑_{x ∈ S_3} χ_i(x a x⁻¹ b) = 6 · χ_i(a) · χ_i(b)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.s3_orbital_character_product` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L571-L576

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.s3_orbital_character_product (i : S3Irrep) (a b : S3) :
    s3Dim i * sumS3 (fun x => s3Chi i (s3Mul (s3Mul (s3Mul x a) (s3Inv x)) b))
      = 6 * s3Chi i a * s3Chi i b := by sorry
