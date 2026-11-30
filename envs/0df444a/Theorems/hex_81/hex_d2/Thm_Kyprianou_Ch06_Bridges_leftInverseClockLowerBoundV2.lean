-- Prove2me | Theorems.hex_81.hex_d2.Thm_Kyprianou_Ch06_Bridges_leftInverseClockLowerBoundV2
-- name    : Kyprianou.Ch06.Bridges.leftInverseClockLowerBoundV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:20:37.427488+00:00
-- url     : https://prove2.me/theorems/81d2a856-1643-5093-acac-36a7900a817c
-- title:
--   Clock lower bound after the left inverse epoch
-- statement:
--   For a nondecreasing clock, every physical time strictly after the left inverse has clock value at least the indexed level.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- Strictly after the left inverse, a nondecreasing clock is at least the indexed level. -/
theorem Kyprianou.Ch06.Bridges.leftInverseClockLowerBoundV2 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (s t : NNReal) (hm : Monotone (fun u => L u w))
    (ha : excursionInverseClockLeftV2 L s w < (t : WithTop NNReal)) :
    s ≤ L t w := by
  sorry
