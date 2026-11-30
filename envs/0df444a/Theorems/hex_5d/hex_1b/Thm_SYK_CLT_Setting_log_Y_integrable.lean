-- Prove2me | Theorems.hex_5d.hex_1b.Thm_SYK_CLT_Setting_log_Y_integrable
-- name    : SYK.CLT.Setting.log_Y_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:37.785971+00:00
-- url     : https://prove2.me/theorems/5d1b63f9-25ba-576d-bbac-267ba9861460
-- title:
--   Setting: log Y integrable
-- statement:
--   The Setting construction uses the log Y integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L224-L228
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L224-L228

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

theorem SYK.CLT.Setting.log_Y_integrable (β : ℝ) (n : ℕ) :
    Integrable (fun g ↦ Real.log (S.Y β n g))
      (standardGaussianMeasure (S.N n) q) := by sorry
