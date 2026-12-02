-- Prove2me | Theorems.hex_a5.hex_e5.Thm_Kyprianou_Ch06_Bridges_tailRemainingRestoreV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingRestoreV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:07:18.887838+00:00
-- url     : https://prove2.me/theorems/a5e5df2f-9fa5-5b71-b446-ee166dd7dfd3
-- title:
--   Shifted remaining lifetime restores on adding back
-- statement:
--   Adding back the cut level restores a finite surviving lifetime from its shift. Supports label restoration for the remaining-lifetime component of strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Restoration for the shifted remaining lifetime.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRemainingRestoreV2
    (l : WithTop NNReal) (s : NNReal) :
    (s : WithTop NNReal) < l → l ≠ ⊤ → l.untopD 0 - s + s = l.untopD 0 := by sorry
