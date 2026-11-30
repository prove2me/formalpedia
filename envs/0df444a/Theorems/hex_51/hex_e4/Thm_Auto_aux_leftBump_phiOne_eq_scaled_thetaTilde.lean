-- Prove2me | Theorems.hex_51.hex_e4.Thm_Auto_aux_leftBump_phiOne_eq_scaled_thetaTilde
-- name    : Auto.aux_leftBump_phiOne_eq_scaled_thetaTilde
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:55.574771+00:00
-- url     : https://prove2.me/theorems/51e432ab-b30e-57a5-87af-03ed5a69fe7a
-- title:
--   Auto: aux left Bump phi One eq scaled theta Tilde
-- statement:
--   The Auto construction uses the aux left Bump phi One eq scaled theta Tilde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4581-L4638
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4581-L4638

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

theorem Auto.aux_leftBump_phiOne_eq_scaled_thetaTilde (b : windowBasedBumpFunctions)
    (k : ℤ) :
    windowBasedBumpFunctions.phiOne b k =
      fun x => (2 : ℝ) ^ k *
        aux_oneRescaled ((2 : ℝ) ^ k) (windowBasedBumpFunctions.thetaTilde b) x := by sorry
