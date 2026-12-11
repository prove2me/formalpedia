-- Prove2me | Theorems.hex_7f.hex_59.Thm_Mata2024_lemma3_3
-- name    : Mata2024.lemma3_3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:19:51.769119+00:00
-- url     : https://prove2.me/theorems/7f596e64-01a3-522c-9a2f-ccf6bd4cfafa
-- title:
--   Lemma 3.3: derivative in initial reserve
-- statement:
--   For every eligible barrier the value is continuous, with derivative equal to injection cost below zero and one above the barrier. Inside the interval its continuous derivative is the upper exit transform plus injection cost times lower exit transform plus intensity times killed occupation of the payoff derivative. Either one-sided payoff derivative gives the same occupation.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 3.3, equations (3.3)–(3.12).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma3_3 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (b : ℝ) (hb : Eligible M b) :
  let f := fun x => barrierValue M q r β b x w;
    Continuous f ∧
    (∀ x < 0, HasDerivAt f β x) ∧ (∀ x > b, HasDerivAt f 1 x) ∧
    (∀ x ∈ Ioo 0 b, HasDerivAt f
      (phiUp M (q+r) b x+β*phiDown M (q+r) b x+r*exitOccupation M (q+r) b x (rightSlope w)) x ∧
      exitOccupation M (q+r) b x (rightSlope w) = exitOccupation M (q+r) b x (leftSlope w)) ∧
    ContinuousOn (deriv f) (Ioo 0 b) := by
  sorry

end Mata2024
