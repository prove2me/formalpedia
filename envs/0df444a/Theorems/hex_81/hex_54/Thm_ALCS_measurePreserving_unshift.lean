-- Prove2me | Theorems.hex_81.hex_54.Thm_ALCS_measurePreserving_unshift
-- name    : ALCS.measurePreserving_unshift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:07:36.459574+00:00
-- url     : https://prove2.me/theorems/81547b9d-67f6-525e-88b1-27b452b65f9f
-- title:
--   ALCS: measure Preserving unshift
-- statement:
--   `s ↦ -a + s` sends `[a, ∞)` to `ℝ₊`, preserving Lebesgue measure.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L68-L72
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L68-L72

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

theorem ALCS.measurePreserving_unshift (a : ℝ) :
    MeasurePreserving (fun s => -a + s) (volume.restrict (Set.Ici a)) muPlus := by sorry
