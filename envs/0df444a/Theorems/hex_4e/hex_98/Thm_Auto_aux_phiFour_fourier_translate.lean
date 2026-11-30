-- Prove2me | Theorems.hex_4e.hex_98.Thm_Auto_aux_phiFour_fourier_translate
-- name    : Auto.aux_phiFour_fourier_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:37.453591+00:00
-- url     : https://prove2.me/theorems/4e984d02-4867-43ce-b2fb-1985fb817e36
-- title:
--   Auto: aux phi Four fourier translate
-- statement:
--   The Auto construction uses the aux phi Four fourier translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4380-L4391
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4380-L4391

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

theorem Auto.aux_phiFour_fourier_translate
    (f : ℝ → ℂ) (a xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => f (x - a)) xi =
      Real.fourierChar (-(xi * a)) • FourierTransform.fourier f xi := by sorry
