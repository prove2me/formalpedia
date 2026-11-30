-- Prove2me | Theorems.hex_8e.hex_45.Thm_Kyprianou_Ch05_stableReferenceLevyTailV1
-- name    : Kyprianou.Ch05.stableReferenceLevyTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:38:25.0097+00:00
-- url     : https://prove2.me/theorems/8e45b5e9-32e3-47db-965a-aeb3bfa90e92
-- title:
--   Positive tail of the reference stable Levy measure
-- statement:
--   Positive tail of the reference stable Levy measure
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.stableReferenceLevyTailV1 (alpha r : Real) (ha : 0 < alpha) (hb : alpha < 1) (hr : 0 < r) :
    ((volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(-1-alpha)/(-Real.Gamma (-alpha))))) (Ioi r) = ENNReal.ofReal (r^(-alpha)/Real.Gamma (1-alpha)) := by sorry
