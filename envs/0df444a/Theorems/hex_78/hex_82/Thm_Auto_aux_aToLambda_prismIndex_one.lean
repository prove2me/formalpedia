-- Prove2me | Theorems.hex_78.hex_82.Thm_Auto_aux_aToLambda_prismIndex_one
-- name    : Auto.aux_aToLambda.prismIndex_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:11:41.999241+00:00
-- url     : https://prove2.me/theorems/78825846-f625-5b0a-8902-b9fd056e535a
-- title:
--   aux a To Lambda: prism Index one
-- statement:
--   The aux a To Lambda construction uses the prism Index one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L304-L307
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L304-L307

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

theorem Auto.aux_aToLambda.prismIndex_one (d : ℕ) (i : Fin (d + 1)) :
    prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i = i := by sorry
