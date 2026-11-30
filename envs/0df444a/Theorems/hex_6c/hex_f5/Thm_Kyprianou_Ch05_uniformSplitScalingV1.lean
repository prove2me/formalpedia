-- Prove2me | Theorems.hex_6c.hex_f5.Thm_Kyprianou_Ch05_uniformSplitScalingV1
-- name    : Kyprianou.Ch05.uniformSplitScalingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:54:56.629853+00:00
-- url     : https://prove2.me/theorems/6cf5c889-b4e7-45bf-bd5b-eba417a73b35
-- title:
--   Uniform split by a positive jump size is affine substitution
-- statement:
--   Uniform split by a positive jump size is affine substitution
-- source:
--   Kyprianou (2006), Exercise 5.3, uniform split and Tonelli.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.uniformSplitScalingV1
    (f : Real × Real → Real) (v : Real) (hv : 0 < v) :
    (∫ r in Icc (0 : Real) 1, f ((1-r)*v,r*v) ∂volume) =
      v⁻¹ * (∫ y in Icc (0 : Real) v, f (v-y,y) ∂volume) := by sorry
