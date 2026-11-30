-- Prove2me | Theorems.hex_9c.hex_5f.Thm_Auto_aux_leftBumpOne_card_power_bound
-- name    : Auto.aux_leftBumpOne_card_power_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:14:41.516476+00:00
-- url     : https://prove2.me/theorems/9c5f8c8d-2a17-418b-b776-192059e39de2
-- title:
--   Auto: aux left Bump One card power bound
-- statement:
--   The Auto construction uses the aux left Bump One card power bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10321-L10360
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10321-L10360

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

theorem Auto.aux_leftBumpOne_card_power_bound {n J K : ℕ} (hn : 2 ≤ n) (hJ : 0 < J)
    (hK : K ≤ J + 1) :
    ENNReal.ofReal ((K : ℝ) ^ variationExponent n) ≤
      2 * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
