-- Prove2me | Theorems.hex_68.hex_59.Thm_Auto_aux_phiJ_qComplex_hasCompactSupport
-- name    : Auto.aux_phiJ_qComplex_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:45:58.08696+00:00
-- url     : https://prove2.me/theorems/68597fa4-4bb8-514c-bedd-c522fc6da1fd
-- title:
--   Auto: aux phi J q Complex has Compact Support
-- statement:
--   The Auto construction uses the aux phi J q Complex has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2110-L2113
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2110-L2113

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_phiJ_qComplex_hasCompactSupport (q : ℝ → ℝ)
    (hq : HasCompactSupport q) :
    HasCompactSupport (aux_phiJ_qComplex q) := by sorry
