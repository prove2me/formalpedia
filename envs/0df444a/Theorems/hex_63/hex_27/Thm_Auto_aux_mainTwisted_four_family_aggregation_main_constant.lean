-- Prove2me | Theorems.hex_63.hex_27.Thm_Auto_aux_mainTwisted_four_family_aggregation_main_constant
-- name    : Auto.aux_mainTwisted_four_family_aggregation_main_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:15:59.608951+00:00
-- url     : https://prove2.me/theorems/6327a640-8dcd-57ff-8ae4-68155f1263ec
-- title:
--   Auto: aux main Twisted four family aggregation main constant
-- statement:
--   The Auto construction uses the aux main Twisted four family aggregation main constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12055-L12070
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12055-L12070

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
open Filter Finset Topology

theorem Auto.aux_mainTwisted_four_family_aggregation_main_constant {n : ℕ}
    {R E0 E1 E2 E3 : ℝ≥0∞}
    (hC0 : 0 ≤ C_mainBumpOne n) (hC1 : 0 ≤ C_mainBumpTwo n)
    (hC2 : 0 ≤ C_leftBump n) (hC3 : 0 ≤ C_leftBumpOne n)
    (h0 : E0 ≤ ENNReal.ofReal (C_mainBumpOne n) * R)
    (h1 : E1 ≤ ENNReal.ofReal (64 * C_mainBumpTwo n) * R)
    (h2 : E2 ≤ ENNReal.ofReal (C_leftBump n) * R)
    (h3 : E3 ≤ ENNReal.ofReal (64 * C_leftBumpOne n) * R) :
    (4 : ℝ≥0∞) * (E0 + E1 + E2 + E3) ≤
      ENNReal.ofReal (C_mainTwistedTheorem n) * R := by sorry
