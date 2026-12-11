-- Prove2me | Theorems.hex_6b.hex_08.Thm_Width3Beyond3Tenths_int_add_le_add_c
-- name    : Width3Beyond3Tenths.int_add_le_add_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:19:31.852697+00:00
-- url     : https://prove2.me/theorems/6b08f45d-1768-5d85-ae14-e0b9908b4dfb
-- title:
--   Int add le add c
-- statement:
--   ============================================================================ Constructive integer arithmetic helpers (pure Init, 0 Classical.choice) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Width3Beyond3Tenths.int_add_le_add_c` from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L22-L23

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.int_add_le_add_c {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by sorry
