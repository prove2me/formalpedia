-- Prove2me | Theorems.hex_96.hex_38.Thm_Auto_aux_aToLambda_indexPerm_succ
-- name    : Auto.aux_aToLambda.indexPerm_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:07:35.887321+00:00
-- url     : https://prove2.me/theorems/9638861a-a72e-5571-a16c-9457f97af11f
-- title:
--   aux a To Lambda: index Perm succ
-- statement:
--   The aux a To Lambda construction uses the index Perm succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L190-L192
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L190-L192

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

theorem Auto.aux_aToLambda.indexPerm_succ (d : ℕ) (i : Fin (d + 1)) (j : Fin d) :
    indexPerm d i j.succ = i.succAbove j := by sorry
