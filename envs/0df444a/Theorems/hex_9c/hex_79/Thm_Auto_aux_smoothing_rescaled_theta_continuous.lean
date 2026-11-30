-- Prove2me | Theorems.hex_9c.hex_79.Thm_Auto_aux_smoothing_rescaled_theta_continuous
-- name    : Auto.aux_smoothing_rescaled_theta_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:48.090187+00:00
-- url     : https://prove2.me/theorems/9c792da6-6c8a-4c96-85c4-4b489428e5d6
-- title:
--   Auto: aux smoothing rescaled theta continuous
-- statement:
--   The Auto construction uses the aux smoothing rescaled theta continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1320-L1327
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1320-L1327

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

theorem Auto.aux_smoothing_rescaled_theta_continuous
    (b : windowBasedBumpFunctions) (ell : ℤ) :
    Continuous (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b)) := by sorry
