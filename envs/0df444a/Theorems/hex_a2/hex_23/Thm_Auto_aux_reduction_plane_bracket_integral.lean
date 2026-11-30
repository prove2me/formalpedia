-- Prove2me | Theorems.hex_a2.hex_23.Thm_Auto_aux_reduction_plane_bracket_integral
-- name    : Auto.aux_reduction_plane_bracket_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:34.886008+00:00
-- url     : https://prove2.me/theorems/a2232d4e-64ed-5745-99aa-76800f79b5e4
-- title:
--   Auto: aux reduction plane bracket integral
-- statement:
--   The mass of one planar bracket product in the kernel-decay hypothesis of `nReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5806-L5860
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5806-L5860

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

theorem Auto.aux_reduction_plane_bracket_integral (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) :
    (∫ v : RealPlane,
      scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W q.orientation v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W q.orientation v).2)) = 16 := by sorry
