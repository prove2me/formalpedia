-- Prove2me | Theorems.hex_a2.hex_ab.Thm_Auto_aux_reduction_hzero_coordinate_change
-- name    : Auto.aux_reduction_hzero_coordinate_change
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:14.683343+00:00
-- url     : https://prove2.me/theorems/a2abb401-2803-5650-b428-aecd4506830e
-- title:
--   Auto: aux reduction hzero coordinate change
-- statement:
--   The raw diagonal coordinate change used by the height-zero wrapper.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4600-L4616
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4600-L4616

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

theorem Auto.aux_reduction_hzero_coordinate_change {n : ℕ} (D : ReductionData)
    (j : ℤ) (w0 w1 : ℝ) :
    reductionNKernel n D 0 j (w0 - w1, w0 + w1) =
      ∫ p : ℝ, rhoKernel n D.a 0 j (w0 + p) *
        D.kernel j (-w1 - p, w1 - p) := by sorry
