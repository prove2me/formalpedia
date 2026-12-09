-- Prove2me | Theorems.hex_d0.hex_40.Thm_YangMillsClassGapCore_s3_regular_quad_annulus_eq_orbital_and_transfer
-- name    : YangMillsClassGapCore.s3_regular_quad_annulus_eq_orbital_and_transfer
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:30:23.711354+00:00
-- url     : https://prove2.me/theorems/d040ea46-1ab3-51d3-989f-08d80fd772c4
-- title:
--   S3 regular quad annulus eq orbital and transfer: Exact end-to-end theorem for the strictly regular 2-quadrilateral annulus
-- statement:
--   Exact end-to-end theorem for the strictly regular 2-quadrilateral annulus
--   on non-abelian `S_3` for ALL `(a1, a2) : Nat × Nat` and ALL `(g, h) : S3 × S3`:
--   normalizing by `|S_3|^4 = 6^4` yields exact equality with Lemma 3.7 and Theorem 3.9.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.s3_regular_quad_annulus_eq_orbital_and_transfer` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L871-L956

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.s3_regular_quad_annulus_eq_orbital_and_transfer (a1 a2 : Nat) (g h : S3) :
    s3RegularQuadAnnulus a1 a2 g h
      = 6 ^ 3 * sumS3 (fun y => s3Kernel (a1 + a2) (annularWord s3Group g h y))
    ∧ s3RegularQuadAnnulus a1 a2 g h
      = 6 ^ 4 * s3ClassTransfer (a1 + a2) g h := by sorry
