-- Prove2me | Theorems.hex_b3.hex_e3.Thm_Auto_aux_norm_le_two_mul_add_mul_inv_one_add_sq
-- name    : Auto.aux_norm_le_two_mul_add_mul_inv_one_add_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:29.088715+00:00
-- url     : https://prove2.me/theorems/b3e3d04f-bf0e-40a4-a824-89c6da67d35c
-- title:
--   Auto: aux norm le two mul add mul inv one add sq
-- statement:
--   For `Auto.smoothDecay`, a uniform bound together with
--    quadratic decay gives the
--   integrable quadratic majorant used to prove the Wiener-space conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L155-L196
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L155-L196

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_norm_le_two_mul_add_mul_inv_one_add_sq {f : ℝ → ℂ} (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (huniform : ∀ x : ℝ, ‖f x‖ ≤ a)
    (hdecay : ∀ x : ℝ, x ≠ 0 → ‖f x‖ ≤ b * |x|⁻¹ ^ 2) (x : ℝ) :
    ‖f x‖ ≤ 2 * (a + b) * (1 + x ^ 2)⁻¹ := by sorry
