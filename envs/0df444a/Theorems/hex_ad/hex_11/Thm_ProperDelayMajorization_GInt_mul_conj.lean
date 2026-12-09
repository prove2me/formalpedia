-- Prove2me | Theorems.hex_ad.hex_11.Thm_ProperDelayMajorization_GInt_mul_conj
-- name    : ProperDelayMajorization.GInt.mul_conj
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:10:59.502352+00:00
-- url     : https://prove2.me/theorems/ad11f5de-34c8-5218-8bda-de3a89144e54
-- title:
--   Mul conj (ARR-2026-127X6SRKAV9ZSVFM)
-- statement:
--   Formalized theorem `ProperDelayMajorization.GInt.mul_conj` from **Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks** (`ARR-2026-127X6SRKAV9ZSVFM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L50-L55

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.GInt.mul_conj (z : GInt) : mul z z.conj = ⟨z.normSq, 0⟩ := by sorry
