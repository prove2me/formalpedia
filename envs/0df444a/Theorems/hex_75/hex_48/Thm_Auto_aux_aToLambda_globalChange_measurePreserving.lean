-- Prove2me | Theorems.hex_75.hex_48.Thm_Auto_aux_aToLambda_globalChange_measurePreserving
-- name    : Auto.aux_aToLambda.globalChange_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:40:08.584288+00:00
-- url     : https://prove2.me/theorems/754827ac-650a-53fa-8614-811128e67f75
-- title:
--   aux a To Lambda: global Change measure Preserving
-- statement:
--   The aux a To Lambda construction uses the global Change measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L385-L442
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L385-L442

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}

theorem Auto.aux_aToLambda.globalChange_measurePreserving (d : ℕ) :
    MeasurePreserving (globalChange d) volume volume := by sorry
