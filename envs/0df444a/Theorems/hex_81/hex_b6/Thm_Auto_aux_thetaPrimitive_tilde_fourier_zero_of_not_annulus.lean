-- Prove2me | Theorems.hex_81.hex_b6.Thm_Auto_aux_thetaPrimitive_tilde_fourier_zero_of_not_annulus
-- name    : Auto.aux_thetaPrimitive_tilde_fourier_zero_of_not_annulus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:27.201986+00:00
-- url     : https://prove2.me/theorems/81b6c8a9-0156-5560-ae41-656bb162955b
-- title:
--   Auto: aux theta Primitive tilde fourier zero of not annulus
-- statement:
--   The Auto construction uses the aux theta Primitive tilde fourier zero of not annulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4000-L4024
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4000-L4024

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

theorem Auto.aux_thetaPrimitive_tilde_fourier_zero_of_not_annulus
    (b : windowBasedBumpFunctions) (xi : ℝ) (hxi : xi ∉ aux_frequencyAnnulus)
    (hxi0 : xi ≠ 0) :
    FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi = 0 := by sorry
