-- Prove2me | Theorems.hex_b9.hex_63.Thm_Auto_aux_thetaPrimitive_fourier_add_of_integrable
-- name    : Auto.aux_thetaPrimitive_fourier_add_of_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:33.973582+00:00
-- url     : https://prove2.me/theorems/b963eadf-4a65-4969-8b35-024a6c46a995
-- title:
--   Auto: aux theta Primitive fourier add of integrable
-- statement:
--   The Auto construction uses the aux theta Primitive fourier add of integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4081-L4104
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4081-L4104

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

theorem Auto.aux_thetaPrimitive_fourier_add_of_integrable (f g : ℝ → ℂ)
    (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => f x + g x) xi =
      FourierTransform.fourier f xi + FourierTransform.fourier g xi := by sorry
