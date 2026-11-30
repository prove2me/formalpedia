-- Prove2me | Theorems.hex_9b.hex_d0.Thm_MeasureTheory_lintegral_eq_lintegral_sum_slice
-- name    : MeasureTheory.lintegral_eq_lintegral_sum_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:08:47.934326+00:00
-- url     : https://prove2.me/theorems/9bd09488-54d2-42fc-bb57-59ab85c53aeb
-- title:
--   Measure Theory: lintegral eq lintegral sum slice
-- statement:
--   Lebesgue integration with the sum of the coordinates as the first coordinate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean#L39-L52
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean#L39-L52

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical
open MeasureTheory
variable {ι : Type*} [Fintype ι]

theorem MeasureTheory.lintegral_eq_lintegral_sum_slice (i : ι) (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ t : ℝ, ∫⁻ v : {j : ι // j ≠ i} → ℝ,
      f ((Homeomorph.funSplitAt ℝ i).symm (t - ∑ j, v j, v)) := by sorry
