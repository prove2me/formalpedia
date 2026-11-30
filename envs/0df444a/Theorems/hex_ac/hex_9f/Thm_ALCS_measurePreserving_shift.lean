-- Prove2me | Theorems.hex_ac.hex_9f.Thm_ALCS_measurePreserving_shift
-- name    : ALCS.measurePreserving_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:46.036274+00:00
-- url     : https://prove2.me/theorems/ac9f9f36-d8b8-5de7-9413-58a82e6163ec
-- title:
--   ALCS: measure Preserving shift
-- statement:
--   `s ↦ a + s` sends `ℝ₊` to `[a, ∞)`, preserving Lebesgue measure.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L61-L65
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L61-L65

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

theorem ALCS.measurePreserving_shift (a : ℝ) :
    MeasurePreserving (fun s => a + s) muPlus (volume.restrict (Set.Ici a)) := by sorry
