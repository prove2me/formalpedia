-- Prove2me | Theorems.hex_50.hex_87.Thm_SYK_CLT_Setting_centered_log_Y_eq
-- name    : SYK.CLT.Setting.centered_log_Y_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:49.154592+00:00
-- url     : https://prove2.me/theorems/5087f156-3543-5b15-a931-cd59ca11a51b
-- title:
--   Setting: centered log Y eq
-- statement:
--   The two logarithmic centerings agree in `thm:free-energy-clt`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L238-L243
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L238-L243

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

theorem SYK.CLT.Setting.centered_log_Y_eq (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) :
    Real.log (S.Y β n g) -
        (∫ x, Real.log (S.Y β n x) ∂standardGaussianMeasure (S.N n) q) =
      Real.log (S.Z β n g) - S.meanLogZ β n := by sorry
