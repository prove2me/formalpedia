-- Prove2me | Theorems.hex_63.hex_a3.Thm_ProperDelayMajorization_prefixSum_spr_le_leading
-- name    : ProperDelayMajorization.prefixSum_spr_le_leading
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:11:53.828907+00:00
-- url     : https://prove2.me/theorems/63a3feb8-81bb-563b-b801-15ed57de7545
-- title:
--   Prefix Sum spr le leading (ARR-2026-127X6SRKAV9ZSVFM)
-- statement:
--   Formalized theorem `ProperDelayMajorization.prefixSum_spr_le_leading` from **Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks** (`ARR-2026-127X6SRKAV9ZSVFM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L181-L200

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.prefixSum_spr_le_leading (r : Nat) (top bot : List Int)
    (hlen : top.length = bot.length) (hbot : AllNonneg bot) :
    prefixSum r (sprPair top bot) ≤ prefixSum r top := by sorry
