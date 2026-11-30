-- Prove2me | Theorems.hex_d1.hex_83.Thm_Auto_aux_reductionBracketPrev_spaced
-- name    : Auto.aux_reductionBracketPrev_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:41.669124+00:00
-- url     : https://prove2.me/theorems/d18375d4-9c34-51c7-8408-9973bacfcd81
-- title:
--   Auto: aux reduction Bracket Prev spaced
-- statement:
--   The predecessor scale remains multiplicatively spaced.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2887-L2890
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2887-L2890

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

theorem Auto.aux_reductionBracketPrev_spaced (D : ReductionData) :
    SpacedSequence (aux_reductionBracketPrev D) := by sorry
