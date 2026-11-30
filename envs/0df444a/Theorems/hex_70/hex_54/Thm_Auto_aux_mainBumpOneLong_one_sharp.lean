-- Prove2me | Theorems.hex_70.hex_54.Thm_Auto_aux_mainBumpOneLong_one_sharp
-- name    : Auto.aux_mainBumpOneLong_one_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:05:32.021535+00:00
-- url     : https://prove2.me/theorems/7054670a-d80d-5a14-8462-d5fa433e76f6
-- title:
--   Auto: aux main Bump One Long one sharp
-- statement:
--   The Auto construction uses the aux main Bump One Long one sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3091-L3108
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3091-L3108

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

theorem Auto.aux_mainBumpOneLong_one_sharp {n : ℕ} (hn : 2 ≤ n) :
    C_mainBumpOneLongOne n < (1397 / 2048 : ℝ) * (2 : ℝ) ^ 605 := by sorry
