-- Prove2me | Theorems.hex_be.hex_48.Thm_Auto_aux_aToLambda_coordinatePerm_apply_index
-- name    : Auto.aux_aToLambda.coordinatePerm_apply_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:37:33.176154+00:00
-- url     : https://prove2.me/theorems/be48f6af-9ce2-5e38-b10b-9f4eac6c2419
-- title:
--   aux a To Lambda: coordinate Perm apply index
-- statement:
--   The aux a To Lambda construction uses the coordinate Perm apply index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L135-L141
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L135-L141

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

theorem Auto.aux_aToLambda.coordinatePerm_apply_index (d : ℕ) (i : Fin (d + 1))
    (x : RealVector (d + 1)) (j : Fin (d + 1)) :
    coordinatePerm d i x (indexPerm d i j) = x j := by sorry
