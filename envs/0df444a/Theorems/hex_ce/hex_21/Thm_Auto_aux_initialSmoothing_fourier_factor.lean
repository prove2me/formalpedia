-- Prove2me | Theorems.hex_ce.hex_21.Thm_Auto_aux_initialSmoothing_fourier_factor
-- name    : Auto.aux_initialSmoothing_fourier_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:30.896317+00:00
-- url     : https://prove2.me/theorems/ce21db45-420a-4a12-a2b7-c5ca3af8a32f
-- title:
--   Auto: aux initial Smoothing fourier factor
-- statement:
--   The Auto construction uses the aux initial Smoothing fourier factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1215-L1240
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1215-L1240

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_initialSmoothing_fourier_factor
    (D : ReductionData) (hsupport : aux_frequencyDiagonalBound D)
    (j : ℤ) (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (D.kernel j) xi *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (D.a (j - 1) * (xi 0 + xi 1)) =
      aux_planeFourier (D.kernel j) xi := by sorry
