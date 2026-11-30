-- Prove2me | Theorems.hex_97.hex_b7.Thm_Auto_aux_aToLambda_globalChange_involutive
-- name    : Auto.aux_aToLambda.globalChange_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:12:44.383102+00:00
-- url     : https://prove2.me/theorems/97b7aa56-7fd9-54bd-87bd-93789a8514ac
-- title:
--   aux a To Lambda: global Change involutive
-- statement:
--   The aux a To Lambda construction uses the global Change involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L377-L383
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L377-L383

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

theorem Auto.aux_aToLambda.globalChange_involutive (d : ℕ)
    (q : RealVector (d + 1) × (ℝ × ℝ)) :
    globalChange d (globalChange d q) = q := by sorry
