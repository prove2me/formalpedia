-- Prove2me | Theorems.hex_b6.hex_aa.Thm_Auto_aux_leftBumpOneShort_whitney_lift_positive
-- name    : Auto.aux_leftBumpOneShort_whitney_lift_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:10:03.65869+00:00
-- url     : https://prove2.me/theorems/b6aad056-3399-58fc-8d49-0a5158b23c75
-- title:
--   Auto: aux left Bump One Short whitney lift positive
-- statement:
--   The Auto construction uses the aux left Bump One Short whitney lift positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6709-L6733
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6709-L6733

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_leftBumpOneShort_whitney_lift_positive
    (M : RealPlane → ℝ)
    (hquad : ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * M v) :
    ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ u : RealVector 1 × RealVector 1,
        g (u.1 0) * g (u.2 0) * aux_liftPlaneKernel M u := by sorry
