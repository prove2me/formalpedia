-- Prove2me | Theorems.hex_6e.hex_0d.Thm_Kyprianou_Ch06_Bridges_tailLifeAddRestoreV2
-- name    : Kyprianou.Ch06.Bridges.tailLifeAddRestoreV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:00:18.077322+00:00
-- url     : https://prove2.me/theorems/6e0daa40-19fa-5dd3-89e2-47ce22baf788
-- title:
--   Tail life shift restores finite lifetime
-- statement:
--   Subtracting then re-adding a surviving label restores finite total local time; supports strict-tail prior/tail split.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 strict-tail regeneration; surviving label shift inversion.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.tailLifeAddRestoreV2
    (life : WithTop NNReal) (s : NNReal) (hlt : (s : WithTop NNReal) < life) (hne : life ≠ Top.top) : ((((life.untopD 0 - s) + s : NNReal) : WithTop NNReal) = life) := by sorry
