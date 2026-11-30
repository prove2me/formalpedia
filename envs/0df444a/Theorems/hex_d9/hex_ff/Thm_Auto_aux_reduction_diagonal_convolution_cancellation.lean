-- Prove2me | Theorems.hex_d9.hex_ff.Thm_Auto_aux_reduction_diagonal_convolution_cancellation
-- name    : Auto.aux_reduction_diagonal_convolution_cancellation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:24.677714+00:00
-- url     : https://prove2.me/theorems/d9ffdb9d-a6f0-508e-9eba-49424b240803
-- title:
--   Auto: aux reduction diagonal convolution cancellation
-- statement:
--   The coordinate-change form of diagonal cancellation used in the reduction
--   bracket estimates.  It permits subtraction at an arbitrary reference value
--   of the one-dimensional kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L670-L742
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L670-L742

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

theorem Auto.aux_reduction_diagonal_convolution_cancellation
    {rho : ℝ → ℝ} (hrho : MemW0 rho) (M : RealPlane → ℝ) (hM : MemW0 M)
    (hcancel : ∀ x : ℝ, ∫ q : ℝ, M (x + q, q) = 0) (x y c : ℝ) :
    (∫ p : ℝ, M (x + y - p, y - p) * rho p) =
      ∫ q : ℝ, M (x + q, q) * (rho (y - q) - rho c) := by sorry
