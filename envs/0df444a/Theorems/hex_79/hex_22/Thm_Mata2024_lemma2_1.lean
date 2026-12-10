-- Prove2me | Theorems.hex_79.hex_22.Thm_Mata2024_lemma2_1
-- name    : Mata2024.lemma2_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:12:55.129496+00:00
-- url     : https://prove2.me/theorems/79224e58-094b-5c6f-87a8-f09c50b61f6b
-- title:
--   Lemma 2.1: admissibility and finite barrier value
-- statement:
--   For every eligible double barrier both expected discounted payments are finite. The terminal occupation reward is finite, and the policy is admissible with the stated real barrier profile.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 2.1.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma2_1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (b x : ℝ) (hb : Eligible M b) :
  let π := barrier M b x;
    Admissible M (q+r) x π ∧ dividendNPV P (q+r) π < ⊤ ∧
    injectionNPV P (q+r) π < ⊤ ∧
    terminalValue M q r β x w π = (barrierValue M q r β b x w : EReal) := by
  sorry

end Mata2024
