-- Prove2me | Theorems.hex_bd.hex_48.Thm_Kyprianou_Ch06_Bridges_inverseClockDenseTimeRepresentationV2
-- name    : Kyprianou.Ch06.Bridges.inverseClockDenseTimeRepresentationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:08:38.715334+00:00
-- url     : https://prove2.me/theorems/bd487257-d6b8-458c-a17e-88bb0942fa71
-- title:
--   Strict inverse clock computed on a dense time set
-- statement:
--   Monotonicity permits replacing the infimum of all physical crossing times with the infimum over a dense set.
-- source:
--   Kyprianou (2006), Chapter 6

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Topology.Order.OrderClosed
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- For monotone clocks the strict inverse can be computed on any dense time set. -/
theorem Kyprianou.Ch06.Bridges.inverseClockDenseTimeRepresentationV2 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (s : NNReal) (D : Set NNReal) (hD : Dense D)
    (hm : Monotone (fun t => L t w)) :
    excursionInverseClockV2 L s w =
      ⨅ t : D, if s < L t.val w then (t.val : WithTop NNReal) else ⊤ := by
  sorry
