-- Prove2me | Theorems.hex_b0.hex_9d.Thm_ProperDelayMajorization_sprPair_shift_invariant
-- name    : ProperDelayMajorization.sprPair_shift_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:11:42.310818+00:00
-- url     : https://prove2.me/theorems/b09dec81-a329-5783-bd9a-2c3506a5d7cb
-- title:
--   Spr Pair shift invariant (ARR-2026-127X6SRKAV9ZSVFM)
-- statement:
--   Formalized theorem `ProperDelayMajorization.sprPair_shift_invariant` from **Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks** (`ARR-2026-127X6SRKAV9ZSVFM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L152-L163

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.sprPair_shift_invariant (c : Int) (top bot : List Int) :
    sprPair (shiftList c top) (shiftList c bot) = sprPair top bot := by sorry
