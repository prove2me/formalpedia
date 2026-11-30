-- Prove2me | Theorems.hex_a8.hex_1f.Thm_Auto_aux_smoothing_raw_convolution_l1_bound
-- name    : Auto.aux_smoothing_raw_convolution_l1_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:46.9922+00:00
-- url     : https://prove2.me/theorems/a81f13a2-d375-4b29-98ab-fbbf66e5e167
-- title:
--   Auto: aux smoothing raw convolution l1 bound
-- statement:
--   The Auto construction uses the aux smoothing raw convolution l1 bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1615-L1643
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1615-L1643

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

theorem Auto.aux_smoothing_raw_convolution_l1_bound (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x : ℝ, ‖aux_realConvolution f g x‖) ≤
      (∫ x : ℝ, ‖f x‖) * (∫ x : ℝ, ‖g x‖) := by sorry
