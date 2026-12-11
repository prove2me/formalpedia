-- Prove2me | Theorems.hex_a9.hex_42.Thm_Mata2024_lemma4_1
-- name    : Mata2024.lemma4_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:24:08.36842+00:00
-- url     : https://prove2.me/theorems/a9421081-44f0-5fde-849e-b82afed67c79
-- title:
--   Lemma 4.1: finite-width affine brackets
-- statement:
--   There exist affine lower and upper bounds of slope one in each regime, both in the continuation class and with finite uniform difference, bracketing the true value. The lower intercept is the value at zero.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 4.1 and Appendix A.4.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma4_1 {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  ∃ lo hi : ℝ → E → ℝ,
    Dspace S β lo ∧ Dspace S β hi ∧ supDist lo hi < ⊤ ∧
    (∀ x ≥ 0, ∀ i, lo x i = x+V S β 0 i ∧ lo x i ≤ V S β x i ∧ V S β x i ≤ hi x i) ∧
    ∃ C : E → ℝ, ∀ x ≥ 0, ∀ i, hi x i = x+C i := by
  sorry

end Mata2024
