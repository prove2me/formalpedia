-- Prove2me | Theorems.hex_b2.hex_f2.Thm_Auto_aux_reductionBracketMax_spaced
-- name    : Auto.aux_reductionBracketMax_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:55.390121+00:00
-- url     : https://prove2.me/theorems/b2f2e878-b950-5bfc-a38e-44da2b7871e8
-- title:
--   Auto: aux reduction Bracket Max spaced
-- statement:
--   Pointwise maxima of the scale sequences used in the bracket slots remain
--   multiplicatively spaced.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2896-L2899
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2896-L2899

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

theorem Auto.aux_reductionBracketMax_spaced {a b : ℤ → ℝ}
    (ha : SpacedSequence a) (hb : SpacedSequence b) :
    SpacedSequence (aux_reductionBracketMax a b) := by sorry
