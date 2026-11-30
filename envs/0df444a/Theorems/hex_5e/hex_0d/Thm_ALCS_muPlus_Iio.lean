-- Prove2me | Theorems.hex_5e.hex_0d.Thm_ALCS_muPlus_Iio
-- name    : ALCS.muPlus_Iio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:22.113449+00:00
-- url     : https://prove2.me/theorems/5e0d0e79-2644-517b-ae01-e0a14b249f1d
-- title:
--   ALCS: mu Plus Iio
-- statement:
--   The ALCS construction uses the mu Plus Iio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L217-L219
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L217-L219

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
variable {p : ℝ≥0∞}

theorem ALCS.muPlus_Iio (τ : ℝ) : muPlus (Set.Iio τ) = ENNReal.ofReal τ := by sorry
