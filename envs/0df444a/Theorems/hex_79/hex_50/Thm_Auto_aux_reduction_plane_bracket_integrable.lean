-- Prove2me | Theorems.hex_79.hex_50.Thm_Auto_aux_reduction_plane_bracket_integrable
-- name    : Auto.aux_reduction_plane_bracket_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:42.85476+00:00
-- url     : https://prove2.me/theorems/79507173-ef97-532a-b695-145a9535728d
-- title:
--   Auto: aux reduction plane bracket integrable
-- statement:
--   Integrability of the planar bracket product used to sum the kernel-decay majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5863-L5890
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5863-L5890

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

theorem Auto.aux_reduction_plane_bracket_integrable (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) :
    Integrable (fun v : RealPlane =>
      scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W q.orientation v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W q.orientation v).2)) := by sorry
