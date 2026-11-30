-- Prove2me | Theorems.hex_d8.hex_75.Thm_ALCS_shiftLeft_ae
-- name    : ALCS.shiftLeft_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:57:04.052387+00:00
-- url     : https://prove2.me/theorems/d8751018-6440-4048-9b11-8f03139780e8
-- title:
--   ALCS: shift Left ae
-- statement:
--   The ALCS construction uses the shift Left ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L149-L151
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L149-L151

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

theorem ALCS.shiftLeft_ae (a : ℝ) (u : Lp U p muPlus) :
    ⇑(shiftLeft a u) =ᵐ[muPlus] (zeroExt ⇑u ∘ fun s => a + s) := by sorry
