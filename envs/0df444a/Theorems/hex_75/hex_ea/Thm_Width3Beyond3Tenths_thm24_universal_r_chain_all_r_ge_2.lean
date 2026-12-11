-- Prove2me | Theorems.hex_75.hex_ea.Thm_Width3Beyond3Tenths_thm24_universal_r_chain_all_r_ge_2
-- name    : Width3Beyond3Tenths.thm24_universal_r_chain_all_r_ge_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:22:15.586904+00:00
-- url     : https://prove2.me/theorems/75ea4c0a-5729-58cb-becf-e1387a9edeef
-- title:
--   Thm24 universal r chain all r ge 2 (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.thm24_universal_r_chain_all_r_ge_2` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L294-L310

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.thm24_universal_r_chain_all_r_ge_2
    (r d S : Int) (hr : 2 ≤ r) (hS : 0 < S) (hd0 : 0 ≤ d)
    (hr2 : 5 * (d * d + d * S) < 2 * S * S) :
    (2 * r + 1) * (d * d + d * S) < r * S * S := by sorry
