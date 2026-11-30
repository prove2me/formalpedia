-- Prove2me | Theorems.hex_4a.hex_07.Thm_Auto_aux_leftBumpOne_phiTwo_eq_neg_oneRescaled_phiFour
-- name    : Auto.aux_leftBumpOne_phiTwo_eq_neg_oneRescaled_phiFour
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:50.76737+00:00
-- url     : https://prove2.me/theorems/4a07a5eb-e28b-55e9-bf49-57fe5d560399
-- title:
--   Auto: aux left Bump One phi Two eq neg one Rescaled phi Four
-- statement:
--   The Auto construction uses the aux left Bump One phi Two eq neg one Rescaled phi Four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11066-L11088
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11066-L11088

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

theorem Auto.aux_leftBumpOne_phiTwo_eq_neg_oneRescaled_phiFour (b : windowBasedBumpFunctions)
    (k : ℤ) :
    windowBasedBumpFunctions.phiTwo b k =
      -aux_oneRescaled ((2 : ℝ) ^ k) (windowBasedBumpFunctions.phiFour b k) := by sorry
