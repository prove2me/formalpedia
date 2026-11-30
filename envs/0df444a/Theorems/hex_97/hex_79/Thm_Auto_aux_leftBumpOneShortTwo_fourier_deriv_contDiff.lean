-- Prove2me | Theorems.hex_97.hex_79.Thm_Auto_aux_leftBumpOneShortTwo_fourier_deriv_contDiff
-- name    : Auto.aux_leftBumpOneShortTwo_fourier_deriv_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:31.142491+00:00
-- url     : https://prove2.me/theorems/97791f8f-e4ca-5861-a8f3-e6d2471ac5a6
-- title:
--   Auto: aux left Bump One Short Two fourier deriv cont Diff
-- statement:
--   The Auto construction uses the aux left Bump One Short Two fourier deriv cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7309-L7311
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7309-L7311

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

theorem Auto.aux_leftBumpOneShortTwo_fourier_deriv_contDiff (b : windowBasedBumpFunctions) :
    ContDiff ℝ 2 (deriv (aux_leftBumpOneShortTwo_fourier b)) := by sorry
