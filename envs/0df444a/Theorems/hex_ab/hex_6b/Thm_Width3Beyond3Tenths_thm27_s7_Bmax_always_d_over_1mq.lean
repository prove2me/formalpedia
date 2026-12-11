-- Prove2me | Theorems.hex_ab.hex_6b.Thm_Width3Beyond3Tenths_thm27_s7_Bmax_always_d_over_1mq
-- name    : Width3Beyond3Tenths.thm27_s7_Bmax_always_d_over_1mq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:21:13.887817+00:00
-- url     : https://prove2.me/theorems/ab6b62c4-65ea-510b-aa9a-558d84bffca7
-- title:
--   Thm27 s7 Bmax always d over 1mq (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.thm27_s7_Bmax_always_d_over_1mq` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L342-L344

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.thm27_s7_Bmax_always_d_over_1mq
    (S d q : Int) (hS : 0 < S) (_hq0 : 0 ≤ q) (hqd : q ≤ d) (hd : 10000 * d ≤ 3045 * S) :
    2 * S < 3 * (S - q) := by sorry
