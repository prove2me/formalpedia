-- Prove2me | Theorems.hex_6a.hex_5b.Thm_Auto_aux_leftBumpOneShortTwo_fourier_deriv_zero_outside
-- name    : Auto.aux_leftBumpOneShortTwo_fourier_deriv_zero_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:46.959211+00:00
-- url     : https://prove2.me/theorems/6a5b5206-2868-4e33-97de-fd3ebfc3a582
-- title:
--   Auto: aux left Bump One Short Two fourier deriv zero outside
-- statement:
--   The Auto construction uses the aux left Bump One Short Two fourier deriv zero outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7194-L7210
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7194-L7210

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

theorem Auto.aux_leftBumpOneShortTwo_fourier_deriv_zero_outside (b : windowBasedBumpFunctions)
    (m : ℕ) (xi : ℝ) (hxi : xi ∉ aux_frequencyAnnulus) :
    iteratedDeriv m (aux_leftBumpOneShortTwo_fourier b) xi = 0 := by sorry
