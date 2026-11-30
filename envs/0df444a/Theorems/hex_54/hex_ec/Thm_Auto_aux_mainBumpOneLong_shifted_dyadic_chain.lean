-- Prove2me | Theorems.hex_54.hex_ec.Thm_Auto_aux_mainBumpOneLong_shifted_dyadic_chain
-- name    : Auto.aux_mainBumpOneLong_shifted_dyadic_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:05:17.566131+00:00
-- url     : https://prove2.me/theorems/54ec8dbb-a007-5e83-9ff6-dcd20dcbade3
-- title:
--   Auto: aux main Bump One Long shifted dyadic chain
-- statement:
--   The Auto construction uses the aux main Bump One Long shifted dyadic chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2933-L2963
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2933-L2963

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

theorem Auto.aux_mainBumpOneLong_shifted_dyadic_chain {J : ℕ}
    (k : aux_dyadicChain J) :
    ∃ q : aux_dyadicChain J, ∀ j : Fin J, q.1 j.castSucc = k.1 j.succ := by sorry
