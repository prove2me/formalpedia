-- Prove2me | Theorems.hex_83.hex_47.Thm_Auto_aux_planeFourier_nonWhitneyCorrection
-- name    : Auto.aux_planeFourier_nonWhitneyCorrection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:12.084296+00:00
-- url     : https://prove2.me/theorems/8347a312-a250-5cdf-b628-0ab60a9b4f94
-- title:
--   Auto: aux plane Fourier non Whitney Correction
-- statement:
--   The Auto construction uses the aux plane Fourier non Whitney Correction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2780-L2798
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2780-L2798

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

theorem Auto.aux_planeFourier_nonWhitneyCorrection
    (f g h : ℝ → ℝ) (hf : MemW0 f) (hg : MemW0 g) (hh : MemW0 h)
    (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (fun v => tensorSquare f v -
      (tensorSquare h v - tensorSquare g v)) xi =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 0) *
          FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 1) +
        FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (xi 0) *
          FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (xi 1) -
        FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) (xi 0) *
          FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) (xi 1) := by sorry
