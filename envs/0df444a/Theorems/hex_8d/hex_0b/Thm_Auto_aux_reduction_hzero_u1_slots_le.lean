-- Prove2me | Theorems.hex_8d.hex_0b.Thm_Auto_aux_reduction_hzero_u1_slots_le
-- name    : Auto.aux_reduction_hzero_u1_slots_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:40.483572+00:00
-- url     : https://prove2.me/theorems/8d0bb360-7cbc-5c1f-a476-00dbea44a4af
-- title:
--   Auto: aux reduction hzero u1 slots le
-- statement:
--   The two active orientation-one slots are bounded by the padded eight-slot sum.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4138-L4161
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4138-L4161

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

theorem Auto.aux_reduction_hzero_u1_slots_le (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ)
    (hqu : q.orientation = 1) :
    scaledBracketBumpReal (7 / 6 : ℝ)
        (max (D.a (j - 1)) (q.left j)) (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
    scaledBracketBumpReal (7 / 6 : ℝ)
        (max (D.a j) (q.left j)) (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) ≤
      ∑ slot : Fin 8,
        aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by sorry
