-- Prove2me | Theorems.hex_b5.hex_6f.Thm_Auto_aux_thetaPrimitive_x_theta_fourier_zero_of_not_annulus
-- name    : Auto.aux_thetaPrimitive_x_theta_fourier_zero_of_not_annulus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:51.665757+00:00
-- url     : https://prove2.me/theorems/b56f202e-f9e3-41e5-b69e-d08d79352a92
-- title:
--   Auto: aux theta Primitive x theta fourier zero of not annulus
-- statement:
--   The Auto construction uses the aux theta Primitive x theta fourier zero of not annulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4138-L4166
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4138-L4166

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

theorem Auto.aux_thetaPrimitive_x_theta_fourier_zero_of_not_annulus
    (b : windowBasedBumpFunctions) (xi : ℝ) (hxi : xi ∉ aux_frequencyAnnulus) :
    FourierTransform.fourier
      (fun x : ℝ => (x * windowBasedBumpFunctions.theta b x : ℂ)) xi = 0 := by sorry
