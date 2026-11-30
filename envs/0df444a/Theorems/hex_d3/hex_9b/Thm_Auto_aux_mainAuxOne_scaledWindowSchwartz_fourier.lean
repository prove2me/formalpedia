-- Prove2me | Theorems.hex_d3.hex_9b.Thm_Auto_aux_mainAuxOne_scaledWindowSchwartz_fourier
-- name    : Auto.aux_mainAuxOne_scaledWindowSchwartz_fourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:20.447502+00:00
-- url     : https://prove2.me/theorems/d39b2d80-957c-4801-ab26-6cbee42620eb
-- title:
--   Auto: aux main Aux One scaled Window Schwartz fourier
-- statement:
--   The Auto construction uses the aux main Aux One scaled Window Schwartz fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L206-L218
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L206-L218

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_mainAuxOne_scaledWindowSchwartz_fourier (psi : SchwartzMap ℝ ℝ)
    (t : ℝ) (ht : 0 < t) (xi : ℝ) :
    FourierTransform.fourier
        (fun x : ℝ => (aux_mainAuxOne_scaledWindowSchwartz psi t ht x : ℂ)) xi =
      ((2 : ℝ) ^ (-2 : ℤ) : ℂ) *
        FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * xi) := by sorry
