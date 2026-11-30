-- Prove2me | Theorems.hex_7f.hex_ed.Thm_Auto_aux_mainBumpTwo_psi_apply
-- name    : Auto.aux_mainBumpTwo_psi_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:28:34.515143+00:00
-- url     : https://prove2.me/theorems/7fed0e00-4029-57d6-be4b-d1914521b895
-- title:
--   Auto: aux main Bump Two psi apply
-- statement:
--   The Auto construction uses the aux main Bump Two psi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4133-L4137
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4133-L4137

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

theorem Auto.aux_mainBumpTwo_psi_apply (b : windowBasedBumpFunctions) (k : ℤ)
    (x : ℝ) :
    aux_mainBumpTwo_psi b k x = (C_absDerivFourierTPhiThreeLe 2)⁻¹ *
      windowBasedBumpFunctions.phiThree b k x := by sorry
