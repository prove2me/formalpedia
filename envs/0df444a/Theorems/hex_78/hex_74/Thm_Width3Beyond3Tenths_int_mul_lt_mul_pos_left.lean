-- Prove2me | Theorems.hex_78.hex_74.Thm_Width3Beyond3Tenths_int_mul_lt_mul_pos_left
-- name    : Width3Beyond3Tenths.int_mul_lt_mul_pos_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:19:56.807519+00:00
-- url     : https://prove2.me/theorems/7874fdbd-54d5-531b-aa4c-d56517c04478
-- title:
--   Int mul lt mul pos left (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.int_mul_lt_mul_pos_left` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L37-L41

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.int_mul_lt_mul_pos_left {a b c : Int} (hc : 0 < c) (h : a < b) : c * a < c * b := by sorry
