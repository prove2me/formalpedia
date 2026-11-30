-- Prove2me | Theorems.hex_62.hex_20.Thm_Auto_aux_aToLambda_rawShearLinearEquiv_comp_self
-- name    : Auto.aux_aToLambda.rawShearLinearEquiv_comp_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:05:50.816872+00:00
-- url     : https://prove2.me/theorems/622057ff-b53a-54bc-ac4d-b818e555e82c
-- title:
--   aux a To Lambda: raw Shear Linear Equiv comp self
-- statement:
--   The aux a To Lambda construction uses the raw Shear Linear Equiv comp self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L83-L88
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L83-L88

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

theorem Auto.aux_aToLambda.rawShearLinearEquiv_comp_self (i : Fin n) :
    (rawShearLinearEquiv i).toLinearMap.comp (rawShearLinearEquiv i).toLinearMap =
      LinearMap.id := by sorry
