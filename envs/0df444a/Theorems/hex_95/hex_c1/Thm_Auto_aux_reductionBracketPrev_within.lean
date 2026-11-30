-- Prove2me | Theorems.hex_95.hex_c1.Thm_Auto_aux_reductionBracketPrev_within
-- name    : Auto.aux_reductionBracketPrev_within
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:44.04113+00:00
-- url     : https://prove2.me/theorems/95c132d8-cedf-4871-b2ff-b4632a3c7f07
-- title:
--   Auto: aux reduction Bracket Prev within
-- statement:
--   The predecessor of the base scale lies at distance at most one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2911-L2917
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2911-L2917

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

theorem Auto.aux_reductionBracketPrev_within (D : ReductionData) :
    WithinSequenceDistance D.a (aux_reductionBracketPrev D) 1 := by sorry
