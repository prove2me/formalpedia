-- Prove2me | Theorems.hex_80.hex_cf.Thm_Auto_aux_mainBumpOneLong_ennreal_add_sq_le
-- name    : Auto.aux_mainBumpOneLong_ennreal_add_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:05:16.072563+00:00
-- url     : https://prove2.me/theorems/80cf6d1e-2ba5-50bd-8d95-a479af4693d5
-- title:
--   Auto: aux main Bump One Long ennreal add sq le
-- statement:
--   The Auto construction uses the aux main Bump One Long ennreal add sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2890-L2907
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2890-L2907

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

theorem Auto.aux_mainBumpOneLong_ennreal_add_sq_le (u v : ℝ≥0∞) :
    (u + v) ^ (2 : ℝ) ≤ 2 * (u ^ (2 : ℝ) + v ^ (2 : ℝ)) := by sorry
