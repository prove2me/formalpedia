-- Prove2me | Theorems.hex_a9.hex_66.Thm_Auto_aux_reductionBracketLambda_spaced
-- name    : Auto.aux_reductionBracketLambda_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:38.48002+00:00
-- url     : https://prove2.me/theorems/a9668017-b4d2-5274-824c-8860516d9c4e
-- title:
--   Auto: aux reduction Bracket Lambda spaced
-- statement:
--   The enlarged base scale remains multiplicatively spaced.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2881-L2884
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2881-L2884

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionBracketLambda_spaced (D : ReductionData) (h : ℕ) :
    SpacedSequence (aux_reductionBracketLambda D h) := by sorry
