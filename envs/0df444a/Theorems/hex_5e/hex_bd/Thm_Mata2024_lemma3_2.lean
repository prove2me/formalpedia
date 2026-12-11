-- Prove2me | Theorems.hex_5e.hex_bd.Thm_Mata2024_lemma3_2
-- name    : Mata2024.lemma3_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:19:41.512336+00:00
-- url     : https://prove2.me/theorems/5ebdb6c7-0b0e-5852-a416-6614a79b89fe
-- title:
--   Lemma 3.2: corrected stochastic verification
-- statement:
--   A continuous test of the specified regularity and linear growth, with global incremental slopes between one and the injection cost, and nonpositive discounted generator plus running reward on positive reserves, majorises the value over all admissible policies.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 3.2, documented correction of (3.2).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma3_2 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (f d e : ℝ → ℝ) (hf : Cline1 f d) (hf2 : ¬ BV M → Cline2 f d e) (hs : Slopes f β) (hg : ∀ x > 0, Integrable (jumpIntegrand f d x) M.ν ∧ generator M f d e x-(q+r)*f x+r*w x ≤ 0) :
  ∀ x : ℝ, terminalOpt M q r β x w ≤ (f x : EReal) := by
  sorry

end Mata2024
