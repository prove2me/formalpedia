-- Prove2me | Theorems.hex_8a.hex_49.Thm_Auto_aux_smoothing_G_mul_rescaled_theta_integrable
-- name    : Auto.aux_smoothing_G_mul_rescaled_theta_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:49.672663+00:00
-- url     : https://prove2.me/theorems/8a49cc38-7552-46a4-9958-f63bb85b8cc7
-- title:
--   Auto: aux smoothing G mul rescaled theta integrable
-- statement:
--   The Auto construction uses the aux smoothing G mul rescaled theta integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1361-L1369
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1361-L1369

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

theorem Auto.aux_smoothing_G_mul_rescaled_theta_integrable
    (b : windowBasedBumpFunctions) (ell : ℤ) (x : ℝ) :
    Integrable (fun y : ℝ => aux_smoothing_G b y *
      aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b) (x - y)) := by sorry
