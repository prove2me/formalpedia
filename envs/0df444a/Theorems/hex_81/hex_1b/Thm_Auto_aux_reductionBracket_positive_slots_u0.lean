-- Prove2me | Theorems.hex_81.hex_1b.Thm_Auto_aux_reductionBracket_positive_slots_u0
-- name    : Auto.aux_reductionBracket_positive_slots_u0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:18.590378+00:00
-- url     : https://prove2.me/theorems/811b02e8-d033-4bcb-b67f-bf56e61d4ae2
-- title:
--   Auto: aux reduction Bracket positive slots u0
-- statement:
--   The five output products from the positive-height orientation-zero
--   convolution are dominated by the corresponding tagged-slot sum.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3180-L3215
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3180-L3215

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

theorem Auto.aux_reductionBracket_positive_slots_u0 (D : ReductionData) (h : ℕ)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ)
    (hh : h ≠ 0) (hu : q.orientation = 0) :
    scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketLambda D h j)
        (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (max (q.left j) (q.right j))
        (Real.sqrt 2 * w1) +
    scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketLambda D h j)
        (w0 - w1) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w0 + w1) +
    scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w0 - w1) *
      scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketLambda D h j)
        (w0 + w1) +
    scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketLambda D h j)
        (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
    scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketLambda D h j)
        (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * w1) ≤
      ∑ slot : Fin 8,
        aux_reductionBracketTerm D h (q, slot) j (w0 - w1, w0 + w1) := by sorry
