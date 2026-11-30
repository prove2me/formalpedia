-- Prove2me | Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
-- name    : Kyprianou.Ch06.Bridges.clockPlateauInteriorNoContactV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:33:17.083659+00:00
-- url     : https://prove2.me/theorems/80fad221-6547-5378-b6ea-10b1e2ea1429
-- title:
--   Interior of a local time plateau has no maximum contact
-- statement:
--   A strict interior point of a constant local-time plateau cannot be a maximum contact when the support of the augmented Stieltjes measure is the closure of maximum contact times.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A strict interior point of a constant local-time plateau is not a
maximum contact, because the Stieltjes measure vanishes in a neighbourhood. -/
theorem Kyprianou.Ch06.Bridges.clockPlateauInteriorNoContactV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (a r u s : NNReal) (har : a < r) (hru : r < u)
    (hconst : L a w = s ∧ L u w = s)
    (hL : HasLocalTimeSupportAtMaximum X L w) :
    X r w ≠ runningMaximum X r w := by
  sorry
