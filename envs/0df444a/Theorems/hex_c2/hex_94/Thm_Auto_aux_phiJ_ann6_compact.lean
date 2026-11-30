-- Prove2me | Theorems.hex_c2.hex_94.Thm_Auto_aux_phiJ_ann6_compact
-- name    : Auto.aux_phiJ_ann6_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:57:50.809328+00:00
-- url     : https://prove2.me/theorems/c294d2d7-ff07-542a-80f3-0492b165367d
-- title:
--   Auto: aux phi J ann6 compact
-- statement:
--   The Auto construction uses the aux phi J ann6 compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2359-L2369
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2359-L2369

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

theorem Auto.aux_phiJ_ann6_compact :
    IsCompact (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6)) := by sorry
