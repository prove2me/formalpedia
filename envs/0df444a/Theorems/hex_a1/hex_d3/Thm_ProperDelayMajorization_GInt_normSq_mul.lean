-- Prove2me | Theorems.hex_a1.hex_d3.Thm_ProperDelayMajorization_GInt_normSq_mul
-- name    : ProperDelayMajorization.GInt.normSq_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:11:09.167269+00:00
-- url     : https://prove2.me/theorems/a1d328f6-af96-5301-8386-1b130086be65
-- title:
--   Norm Sq mul (ARR-2026-127X6SRKAV9ZSVFM)
-- statement:
--   Formalized theorem `ProperDelayMajorization.GInt.normSq_mul` from **Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks** (`ARR-2026-127X6SRKAV9ZSVFM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L57-L81

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.GInt.normSq_mul (z w : GInt) : (mul z w).normSq = z.normSq * w.normSq := by sorry
