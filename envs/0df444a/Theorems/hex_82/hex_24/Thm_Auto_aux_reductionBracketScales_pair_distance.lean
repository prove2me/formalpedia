-- Prove2me | Theorems.hex_82.hex_24.Thm_Auto_aux_reductionBracketScales_pair_distance
-- name    : Auto.aux_reductionBracketScales_pair_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:12.076129+00:00
-- url     : https://prove2.me/theorems/8224edb6-4a32-5eec-99e9-6d6104f6e148
-- title:
--   Auto: aux reduction Bracket Scales pair distance
-- statement:
--   The two components of every tagged bracket scale pair have the advertised
--   pair-distance bound, by symmetry and the triangle inequality through the
--   original base scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3088-L3107
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3088-L3107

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

theorem Auto.aux_reductionBracketScales_pair_distance (D : ReductionData) (h : ℕ)
    (b : ReductionScaleTriple D.a × Fin 8) :
    sequencePairDistance (aux_reductionBracketScales D h b) ≤
      ((2 * (1 + h) : ℕ) : WithTop ℕ) := by sorry
