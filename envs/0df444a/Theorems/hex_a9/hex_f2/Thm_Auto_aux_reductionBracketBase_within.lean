-- Prove2me | Theorems.hex_a9.hex_f2.Thm_Auto_aux_reductionBracketBase_within
-- name    : Auto.aux_reductionBracketBase_within
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:09.027243+00:00
-- url     : https://prove2.me/theorems/a9f248cf-77c8-56e6-8fa9-c82a5ceee531
-- title:
--   Auto: aux reduction Bracket Base within
-- statement:
--   The original base scale lies within every nonzero height budget of itself.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2920-L2923
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2920-L2923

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

theorem Auto.aux_reductionBracketBase_within (D : ReductionData) (k : ℕ) :
    WithinSequenceDistance D.a D.a k := by sorry
