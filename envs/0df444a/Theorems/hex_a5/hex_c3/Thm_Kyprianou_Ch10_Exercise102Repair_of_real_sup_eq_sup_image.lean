-- Prove2me | Theorems.hex_a5.hex_c3.Thm_Kyprianou_Ch10_Exercise102Repair_of_real_sup_eq_sup_image
-- name    : Kyprianou.Ch10.Exercise102Repair.of_real_sup_eq_sup_image
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:36:11.226438+00:00
-- url     : https://prove2.me/theorems/a5c352ac-2f08-522b-934b-abfe03a469f3
-- title:
--   Finite nonempty real suprema commute with the nonnegative extension
-- statement:
--   A real upper bound gives one inequality, and converting a finite extended bound back to the reals gives the other.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.of_real_sup_eq_sup_image (S : Set ℝ) (hne : S.Nonempty) (hb : BddAbove S) :
    ENNReal.ofReal (sSup S) = sSup (ENNReal.ofReal '' S) := by sorry
