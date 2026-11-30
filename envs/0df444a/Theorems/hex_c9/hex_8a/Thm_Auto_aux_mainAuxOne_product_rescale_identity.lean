-- Prove2me | Theorems.hex_c9.hex_8a.Thm_Auto_aux_mainAuxOne_product_rescale_identity
-- name    : Auto.aux_mainAuxOne_product_rescale_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:03:13.728959+00:00
-- url     : https://prove2.me/theorems/c98a95da-d0ab-4566-9e27-1dbba6a4cb34
-- title:
--   Auto: aux main Aux One product rescale identity
-- statement:
--   The Auto construction uses the aux main Aux One product rescale identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L471-L483
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L471-L483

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

theorem Auto.aux_mainAuxOne_product_rescale_identity (psi : SchwartzMap ℝ ℝ)
    (t : ℝ) (ht : 0 < t) (a : ℤ → ℝ) (ha : SpacedSequence a)
    (j : ℤ) (y : RealVector 1 × RealVector 1) :
    aux_liftPlaneKernel
      (tensorSquare (aux_mainAuxOne_windowSchwartz psi (a j * t)
        (mul_pos (ha j).1 ht))) y =
      (2 : ℝ) ^ 4 *
        aux_whitneyProductSequence (aux_mainAuxOne_scaledWindowSchwartz psi t ht) a j y := by sorry
