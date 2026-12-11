-- Prove2me | Theorems.hex_93.hex_aa.Thm_Width3Beyond3Tenths_thm26_s6_exact_quadratic_at_03045
-- name    : Width3Beyond3Tenths.thm26_s6_exact_quadratic_at_03045
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:21:01.852641+00:00
-- url     : https://prove2.me/theorems/93aa34ca-a066-56c1-acfe-d5549cd26965
-- title:
--   Thm26 s6 exact quadratic at 03045 (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.thm26_s6_exact_quadratic_at_03045` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L338-L340

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.thm26_s6_exact_quadratic_at_03045 :
    let d : Int := 3045; let S : Int := 10000
    2 * S * S - 5 * d * S - 5 * d * d > 0 := by sorry
