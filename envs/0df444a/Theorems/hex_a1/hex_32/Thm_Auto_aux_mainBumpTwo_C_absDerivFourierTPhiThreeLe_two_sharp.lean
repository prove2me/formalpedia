-- Prove2me | Theorems.hex_a1.hex_32.Thm_Auto_aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_sharp
-- name    : Auto.aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:07:53.688384+00:00
-- url     : https://prove2.me/theorems/a1329a8d-2e85-4816-9381-75a970377ae7
-- title:
--   Auto: aux main Bump Two C abs Deriv Fourier TPhi Three Le two sharp
-- statement:
--   The Auto construction uses the aux main Bump Two C abs Deriv Fourier TPhi Three Le two sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4402-L4407
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4402-L4407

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

theorem Auto.aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_sharp :
    C_absDerivFourierTPhiThreeLe 2 <
      (41 / 64 : ℝ) * (2 : ℝ) ^ 41 := by sorry
