-- Prove2me | Theorems.hex_7b.hex_b2.Thm_Auto_aux_reduction_hzero_u0_slots
-- name    : Auto.aux_reduction_hzero_u0_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:37.220342+00:00
-- url     : https://prove2.me/theorems/7bb249ce-bdf8-5c7c-a1c5-48d5c7d488c7
-- title:
--   Auto: aux reduction hzero u0 slots
-- statement:
--   Decode the eight height-zero slots for an orientation-zero input triple.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4101-L4135
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4101-L4135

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

theorem Auto.aux_reduction_hzero_u0_slots (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ)
    (hqu : q.orientation = 0) :
    (∑ slot : Fin 8,
      aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1)) =
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a (j - 1)) (q.left j)) (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w0 + w1) +
      scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a (j - 1)) (q.right j)) (w0 + w1) +
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a (j - 1)) (q.left j)) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a (j - 1)) (q.right j)) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * w1) +
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a j) (q.left j)) (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w0 + w1) +
      scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a j) (q.right j)) (w0 + w1) +
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a j) (q.left j)) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a j) (q.right j)) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * w1) := by sorry
