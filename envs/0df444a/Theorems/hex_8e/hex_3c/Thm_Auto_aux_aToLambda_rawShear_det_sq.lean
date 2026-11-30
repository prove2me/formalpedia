-- Prove2me | Theorems.hex_8e.hex_3c.Thm_Auto_aux_aToLambda_rawShear_det_sq
-- name    : Auto.aux_aToLambda.rawShear_det_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:37:20.079698+00:00
-- url     : https://prove2.me/theorems/8e3c5c90-3f41-5e16-a28c-9e878167170f
-- title:
--   aux a To Lambda: raw Shear det sq
-- statement:
--   The aux a To Lambda construction uses the raw Shear det sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L90-L92
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L90-L92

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

theorem Auto.aux_aToLambda.rawShear_det_sq (i : Fin n) :
    LinearMap.det (rawShearLinearEquiv i).toLinearMap ^ 2 = 1 := by sorry
