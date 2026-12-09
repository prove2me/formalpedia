-- Prove2me | Theorems.hex_c3.hex_f8.Thm_YangMillsClassGapCore_s3_raw_annulus_eq_orbital_and_transfer
-- name    : YangMillsClassGapCore.s3_raw_annulus_eq_orbital_and_transfer
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:30:42.23659+00:00
-- url     : https://prove2.me/theorems/c3f85faa-dea1-5f88-b7d1-9117d9466e8a
-- title:
--   S3 raw annulus eq orbital and transfer: Exact end-to-end finite annular theorem on non-abelian `S_3` for ALL areas
-- statement:
--   Exact end-to-end finite annular theorem on non-abelian `S_3` for ALL areas
--   `a1, a2 : Nat` and ALL boundary holonomies `g, h : S_3`:
--   the raw 5-edge annular sum equals `6^4` times the Lemma 3.7 disintegrated
--   orbital integral and `6^5` times the Theorem 3.9 class-function transfer kernel
--   (normalizing by `|S_3|^5 = 6^5` yields exact equality `Z_Γ(g, h) = Z_{a1+a2}(g, h)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.s3_raw_annulus_eq_orbital_and_transfer` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L767-L853

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.s3_raw_annulus_eq_orbital_and_transfer (a1 a2 : Nat) (g h : S3) :
    s3RawAnnulusTwoFaceCut2 a1 a2 g h
      = 6 ^ 4 * sumS3 (fun y => s3Kernel (a1 + a2) (annularWord s3Group g h y))
    ∧ s3RawAnnulusTwoFaceCut2 a1 a2 g h
      = 6 ^ 5 * s3ClassTransfer (a1 + a2) g h := by sorry
