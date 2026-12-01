-- Prove2me | Theorems.hex_94.hex_a4.Thm_Kyprianou_Ch06_Bridges_tailResidualLtIffV2
-- name    : Kyprianou.Ch06.Bridges.tailResidualLtIffV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:46:19.169664+00:00
-- url     : https://prove2.me/theorems/94a46814-96b3-5ead-8ea0-a198331ddaba
-- title:
--   Tail residual lifetime comparison iff
-- statement:
--   On survival with finite lifetime, a shifted label lies below the tail residual iff the unshifted sum lies below the original lifetime.
-- source:
--   Supports strict-tail regeneration e7998f18: translates tail events back to original lifetime events.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailResidualLtIffV2
    (life : WithTop NNReal) (s t : NNReal)
    (hfin : life ≠ ⊤) (hle : s ≤ life.untopD 0) :
    (t : WithTop NNReal) < (if life = ⊤ then (⊤ : WithTop NNReal) else (((life.untopD 0 - s : NNReal)) : WithTop NNReal)) ↔ ((s + t : NNReal) : WithTop NNReal) < life := by sorry
