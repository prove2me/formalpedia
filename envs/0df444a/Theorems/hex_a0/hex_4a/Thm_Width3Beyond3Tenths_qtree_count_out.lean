-- Prove2me | Theorems.hex_a0.hex_4a.Thm_Width3Beyond3Tenths_qtree_count_out
-- name    : Width3Beyond3Tenths.qtree_count_out
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:23:02.335781+00:00
-- url     : https://prove2.me/theorems/a04aba00-1356-5ce9-a748-05da317bb9f0
-- title:
--   Qtree count out (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.qtree_count_out` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L667-L722

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.qtree_count_out (t : QTree) :
    ∀ u0 u1 v0 v1 x y, qtreeValid t u0 u1 v0 v1 = true →
    (x < u0 ∨ u1 ≤ x ∨ y < v0 ∨ v1 ≤ y) → countCovering x y (qtreeLeaves t) = 0 := by sorry
