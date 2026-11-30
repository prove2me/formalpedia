-- Prove2me | Theorems.hex_d6.hex_b4.Thm_Auto_aux_thetaPrimitive_tilde_fourier_deriv
-- name    : Auto.aux_thetaPrimitive_tilde_fourier_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:21.379412+00:00
-- url     : https://prove2.me/theorems/d6b40f0f-926c-5aee-810f-c78ba1e4bd59
-- title:
--   Auto: aux theta Primitive tilde fourier deriv
-- statement:
--   The Auto construction uses the aux theta Primitive tilde fourier deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3964-L3982
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3964-L3982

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

theorem Auto.aux_thetaPrimitive_tilde_fourier_deriv (b : windowBasedBumpFunctions) :
    FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.theta b x : ℂ)) =
      fun xi : ℝ => (2 * Real.pi * Complex.I * (xi : ℂ)) •
        FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi := by sorry
