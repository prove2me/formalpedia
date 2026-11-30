-- Prove2me | Theorems.hex_a8.hex_79.Thm_Auto_aux_aToLambda_insertNth_eraseVector_apply_ne
-- name    : Auto.aux_aToLambda.insertNth_eraseVector_apply_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:08:49.295985+00:00
-- url     : https://prove2.me/theorems/a879136e-0b9f-5cfc-900d-c3dab523fc32
-- title:
--   aux a To Lambda: insert Nth erase Vector apply ne
-- statement:
--   The aux a To Lambda construction uses the insert Nth erase Vector apply ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L230-L235
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L230-L235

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

theorem Auto.aux_aToLambda.insertNth_eraseVector_apply_ne (d : ℕ) (i q : Fin (d + 1))
    (r : ℝ) (x : RealVector (d + 1)) (hqi : q ≠ i) :
    (i.insertNth r (eraseVector i x) : RealVector (d + 1)) q = x q := by sorry
