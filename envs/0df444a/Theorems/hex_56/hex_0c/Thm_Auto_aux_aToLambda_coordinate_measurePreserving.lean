-- Prove2me | Theorems.hex_56.hex_0c.Thm_Auto_aux_aToLambda_coordinate_measurePreserving
-- name    : Auto.aux_aToLambda.coordinate_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:06:34.451261+00:00
-- url     : https://prove2.me/theorems/560cec64-b6d7-5c85-a673-d4949ba80f31
-- title:
--   aux a To Lambda: coordinate measure Preserving
-- statement:
--   The aux a To Lambda construction uses the coordinate measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L157-L159
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L157-L159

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

theorem Auto.aux_aToLambda.coordinate_measurePreserving (d : ℕ) (i : Fin (d + 1)) :
    MeasurePreserving (coordinate d i) volume volume := by sorry
