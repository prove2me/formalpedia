-- Prove2me | Theorems.hex_9a.hex_37.Thm_Auto_aux_thetaPrimitive_theta_fourier_deriv
-- name    : Auto.aux_thetaPrimitive_theta_fourier_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:48.76717+00:00
-- url     : https://prove2.me/theorems/9a37595a-8772-4567-8663-5fb401adb719
-- title:
--   Auto: aux theta Primitive theta fourier deriv
-- statement:
--   The Auto construction uses the aux theta Primitive theta fourier deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4106-L4121
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4106-L4121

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

theorem Auto.aux_thetaPrimitive_theta_fourier_deriv (b : windowBasedBumpFunctions) :
    deriv (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.theta b x : ℂ))) =
      FourierTransform.fourier
        (fun x : ℝ => (-2 * Real.pi * Complex.I * (x : ℂ)) *
          (windowBasedBumpFunctions.theta b x : ℂ)) := by sorry
