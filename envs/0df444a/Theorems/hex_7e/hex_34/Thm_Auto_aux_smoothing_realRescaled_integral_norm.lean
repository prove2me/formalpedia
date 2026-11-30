-- Prove2me | Theorems.hex_7e.hex_34.Thm_Auto_aux_smoothing_realRescaled_integral_norm
-- name    : Auto.aux_smoothing_realRescaled_integral_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:34.167534+00:00
-- url     : https://prove2.me/theorems/7e34e320-67c4-46b4-a32a-63de470b3b9e
-- title:
--   Auto: aux smoothing real Rescaled integral norm
-- statement:
--   The Auto construction uses the aux smoothing real Rescaled integral norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1602-L1613
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1602-L1613

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_smoothing_realRescaled_integral_norm (psi : ℝ → ℝ) (t : ℝ)
    (ht : 0 < t) :
    (∫ x : ℝ, ‖aux_realRescaled t psi x‖) = ∫ x : ℝ, ‖psi x‖ := by sorry
