-- Prove2me | Theorems.hex_bb.hex_2b.Thm_ALCS_tendsto_norm_shiftLeft_sub
-- name    : ALCS.tendsto_norm_shiftLeft_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:36.649141+00:00
-- url     : https://prove2.me/theorems/bb2b0b35-50dd-596f-a8c7-522d8470e345
-- title:
--   ALCS: tendsto norm shift Left sub
-- statement:
--   Continuity of translations in `L^p(ℝ₊; U)` for `p < ∞`: `u (a + ·) → u` as `a → 0`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L296-L305
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L296-L305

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

theorem ALCS.tendsto_norm_shiftLeft_sub [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : Lp U p muPlus) :
    Tendsto (fun a => ‖shiftLeft a u - u‖) (𝓝 0) (𝓝 0) := by sorry
