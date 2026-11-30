-- Prove2me | Theorems.hex_d4.hex_e3.Thm_Auto_aux_smoothing_scaled_convolution_tendsto_L2
-- name    : Auto.aux_smoothing_scaled_convolution_tendsto_L2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:19.507479+00:00
-- url     : https://prove2.me/theorems/d4e36421-12af-5727-8e8f-94584c2566dd
-- title:
--   Auto: aux smoothing scaled convolution tendsto L2
-- statement:
--   The Auto construction uses the aux smoothing scaled convolution tendsto L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1687-L1738
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1687-L1738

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

theorem Auto.aux_smoothing_scaled_convolution_tendsto_L2 (f psi : ℝ → ℝ)
    (hf : Integrable f) (hpsi : Integrable psi) (hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ y, |psi y| ≤ C) :
    Tendsto (fun N : ℕ => eLpNorm
      (aux_realConvolution f (aux_realRescaled ((2 : ℝ) ^ (N : ℤ)) psi))
      2 volume) atTop (nhds 0) := by sorry
