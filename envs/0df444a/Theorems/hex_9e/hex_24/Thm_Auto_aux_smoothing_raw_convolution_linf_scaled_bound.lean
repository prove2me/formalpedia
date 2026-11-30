-- Prove2me | Theorems.hex_9e.hex_24.Thm_Auto_aux_smoothing_raw_convolution_linf_scaled_bound
-- name    : Auto.aux_smoothing_raw_convolution_linf_scaled_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:15.762941+00:00
-- url     : https://prove2.me/theorems/9e247283-4d0a-5ad6-8cd3-a169a77ac0e1
-- title:
--   Auto: aux smoothing raw convolution linf scaled bound
-- statement:
--   The Auto construction uses the aux smoothing raw convolution linf scaled bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1645-L1676
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1645-L1676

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

theorem Auto.aux_smoothing_raw_convolution_linf_scaled_bound (f psi : ℝ → ℝ)
    (hf : Integrable f) (hpsim : Measurable psi) (C t x : ℝ)
    (hC : ∀ y, |psi y| ≤ C) (ht : 0 < t) :
    ‖aux_realConvolution f (aux_realRescaled t psi) x‖ ≤
      (C * t⁻¹) * ∫ y : ℝ, ‖f y‖ := by sorry
