-- Prove2me | Theorems.hex_c0.hex_0b.Thm_ALCS_norm_three_terms_le
-- name    : ALCS.norm_three_terms_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:55.674284+00:00
-- url     : https://prove2.me/theorems/c00b1787-09a2-5e7b-aa41-31c55e2cbbfb
-- title:
--   ALCS: norm three terms le
-- statement:
--   `‖(a + b) - (c + d)‖ ≤ ‖a - c‖ + ‖b‖ + ‖d‖`
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L389-L395
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L389-L395

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]

theorem ALCS.norm_three_terms_le {X : Type*} [NormedAddCommGroup X] (a b c d : X) :
    ‖a + b - (c + d)‖ ≤ ‖a - c‖ + ‖b‖ + ‖d‖ := by sorry
