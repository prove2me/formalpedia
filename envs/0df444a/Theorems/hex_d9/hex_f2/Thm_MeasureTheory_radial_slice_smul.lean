-- Prove2me | Theorems.hex_d9.hex_f2.Thm_MeasureTheory_radial_slice_smul
-- name    : MeasureTheory.radial_slice_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:08:43.795443+00:00
-- url     : https://prove2.me/theorems/d9f203e3-8bed-4b3f-abab-5d1402dec50c
-- title:
--   Measure Theory: radial slice smul
-- statement:
--   Scaling free coordinates in a slice of fixed coordinate sum scales its simplex chart.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean#L29-L36
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean#L29-L36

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

theorem MeasureTheory.radial_slice_smul (i : ι) (t : ℝ) (v : {j : ι // j ≠ i} → ℝ) :
    (Homeomorph.funSplitAt ℝ i).symm (t - ∑ j, t * v j, t • v) =
      t • stdSimplexCoordMap i v := by sorry
