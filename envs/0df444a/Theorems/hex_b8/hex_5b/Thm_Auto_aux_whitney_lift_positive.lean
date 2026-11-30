-- Prove2me | Theorems.hex_b8.hex_5b.Thm_Auto_aux_whitney_lift_positive
-- name    : Auto.aux_whitney_lift_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:45.667285+00:00
-- url     : https://prove2.me/theorems/b85b0d26-b54d-59ee-a66f-16cbab2af8a9
-- title:
--   Auto: aux whitney lift positive
-- statement:
--   The Auto construction uses the aux whitney lift positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4969-L4992
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4969-L4992

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitney_lift_positive (M : RealPlane → ℝ)
    (hquad : ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * M v) :
    ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ u : RealVector 1 × RealVector 1,
        g (u.1 0) * g (u.2 0) * aux_liftPlaneKernel M u := by sorry
