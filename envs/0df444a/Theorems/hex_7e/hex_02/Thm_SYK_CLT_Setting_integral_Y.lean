-- Prove2me | Theorems.hex_7e.hex_02.Thm_SYK_CLT_Setting_integral_Y
-- name    : SYK.CLT.Setting.integral_Y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:42.61292+00:00
-- url     : https://prove2.me/theorems/7e025c2a-f813-5ff6-8edc-9a14a2a54314
-- title:
--   Setting: integral Y
-- statement:
--   The normalization in `eq:Y_N` has expectation one.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L203-L207
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L203-L207

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty
open SYK.CLT.Setting
variable {q : ℕ} (S : Setting q)

theorem SYK.CLT.Setting.integral_Y (β : ℝ) (n : ℕ) :
    (∫ g, S.Y β n g ∂standardGaussianMeasure (S.N n) q) = 1 := by sorry
