-- Prove2me | Theorems.hex_bf.hex_11.Thm_Mata2024_lemma2_2
-- name    : Mata2024.lemma2_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:16:36.042762+00:00
-- url     : https://prove2.me/theorems/bf11985b-5fee-5a61-bbb7-eb8b7e8096c7
-- title:
--   Lemma 2.2: monotonicity and limit of candidate criterion
-- statement:
--   The candidate criterion decreases with nonnegative barrier level. If the terminal payoff's limiting right slope is $l$, the criterion converges to $rl/(q+r)$, strictly below one.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 2.2.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma2_2 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) :
  AntitoneOn (g M (q+r) r β w) (Ici 0) ∧
    ∃ l : ℝ, 0 ≤ l ∧ l < (q+r)/r ∧ Tendsto (rightSlope w) atTop (𝓝 l) ∧
      Tendsto (g M (q+r) r β w) atTop (𝓝 (r/(q+r)*l)) := by
  sorry

end Mata2024
