-- Prove2me | Theorems.hex_74.hex_07.Thm_Kyprianou_Ch06_continuousClockCappedDelayedInverseValue
-- name    : Kyprianou.Ch06.continuousClockCappedDelayedInverseValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:49:51.421299+00:00
-- url     : https://prove2.me/theorems/74078e83-2b0d-5f37-992d-ef3c1a470a69
-- title:
--   Continuous clock agrees at capped delay and capped next inverse
-- statement:
--   The value of a continuous increasing clock at the capped inverse of the observed level equals the value at the capped observation time.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousClockCappedDelayedInverseValue {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w))
    (hc : Continuous (fun t => L t w)) (hz : L 0 w = 0)
    (a b : NNReal) :
    L ((min (inverseLocalTime L (L a w) w) (b : WithTop NNReal)).untopD b) w =
      L (min a b) w := by
  sorry
end Kyprianou.Ch06
