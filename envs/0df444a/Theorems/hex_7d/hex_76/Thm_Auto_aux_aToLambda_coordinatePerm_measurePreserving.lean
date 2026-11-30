-- Prove2me | Theorems.hex_7d.hex_76.Thm_Auto_aux_aToLambda_coordinatePerm_measurePreserving
-- name    : Auto.aux_aToLambda.coordinatePerm_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:37:42.61726+00:00
-- url     : https://prove2.me/theorems/7d765d41-f41a-5ae6-8228-9fee084cb9ad
-- title:
--   aux a To Lambda: coordinate Perm measure Preserving
-- statement:
--   The aux a To Lambda construction uses the coordinate Perm measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L143-L150
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L143-L150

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

theorem Auto.aux_aToLambda.coordinatePerm_measurePreserving (d : ℕ) (i : Fin (d + 1)) :
    MeasurePreserving (coordinatePerm d i) volume volume := by sorry
