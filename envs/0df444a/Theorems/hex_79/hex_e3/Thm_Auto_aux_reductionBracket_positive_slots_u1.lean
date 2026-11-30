-- Prove2me | Theorems.hex_79.hex_e3.Thm_Auto_aux_reductionBracket_positive_slots_u1
-- name    : Auto.aux_reductionBracket_positive_slots_u1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:19.394259+00:00
-- url     : https://prove2.me/theorems/79e3d26b-d5a6-4db6-a03c-c6c928edd478
-- title:
--   Auto: aux reduction Bracket positive slots u1
-- statement:
--   The two positive-height orientation-one occurrences are the first two
--   tagged slots, and their duplicated sum is bounded by the full table.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3221-L3255
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3221-L3255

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

theorem Auto.aux_reductionBracket_positive_slots_u1 (D : ReductionData) (h : ℕ)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ)
    (hh : h ≠ 0) (hu : q.orientation = 1) :
    scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketLambda D h j)
        (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
    scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketLambda D h j)
        (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) ≤
      ∑ slot : Fin 8,
        aux_reductionBracketTerm D h (q, slot) j (w0 - w1, w0 + w1) := by sorry
