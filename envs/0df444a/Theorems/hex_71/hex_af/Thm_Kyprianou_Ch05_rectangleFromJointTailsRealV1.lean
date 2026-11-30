-- Prove2me | Theorems.hex_71.hex_af.Thm_Kyprianou_Ch05_rectangleFromJointTailsRealV1
-- name    : Kyprianou.Ch05.rectangleFromJointTailsRealV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:03:13.46489+00:00
-- url     : https://prove2.me/theorems/71af910b-07d9-4e56-9396-9a8a635f4605
-- title:
--   Finite rectangle mass by four joint tails
-- statement:
--   For any finite real bivariate measure, the mass of a half-open rectangle is the alternating difference of four upper-right tail masses.
-- source:
--   Kyprianou (2006), Theorem 5.7, rectangle approximation

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Ring
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.rectangleFromJointTailsRealV1
    (M : Measure (Real × Real)) [IsFiniteMeasure M]
    (a A b B : Real) (ha : a < A) (hb : b < B) :
    (M (Ioc a A ×ˢ Ioc b B)).toReal =
      (M (Ioi a ×ˢ Ioi b)).toReal - (M (Ioi A ×ˢ Ioi b)).toReal -
      (M (Ioi a ×ˢ Ioi B)).toReal + (M (Ioi A ×ˢ Ioi B)).toReal := by sorry
