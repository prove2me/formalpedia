-- Prove2me | Theorems.hex_c8.hex_73.Thm_ALCS_translateLp_ae
-- name    : ALCS.translateLp_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:37.881875+00:00
-- url     : https://prove2.me/theorems/c873277b-537f-5ee7-a483-7cb3e80cd332
-- title:
--   ALCS: translate Lp ae
-- statement:
--   The ALCS construction uses the translate Lp ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L269-L273
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L269-L273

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

theorem ALCS.translateLp_ae (u : Lp U p muPlus) (a : ℝ) :
    ⇑(translateLp u a) =ᵐ[volume] zeroExt ⇑u ∘ translation a := by sorry
