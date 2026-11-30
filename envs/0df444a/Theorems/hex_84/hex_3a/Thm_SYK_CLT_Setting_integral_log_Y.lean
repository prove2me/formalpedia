-- Prove2me | Theorems.hex_84.hex_3a.Thm_SYK_CLT_Setting_integral_log_Y
-- name    : SYK.CLT.Setting.integral_log_Y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:46.112116+00:00
-- url     : https://prove2.me/theorems/843a970e-d54f-5634-bd01-49796462f42e
-- title:
--   Setting: integral log Y
-- statement:
--   The Setting construction uses the integral log Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L230-L235
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L230-L235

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

theorem SYK.CLT.Setting.integral_log_Y (β : ℝ) (n : ℕ) :
    (∫ g, Real.log (S.Y β n g) ∂standardGaussianMeasure (S.N n) q) =
      S.meanLogZ β n - Real.log (S.meanZ β n) := by sorry
