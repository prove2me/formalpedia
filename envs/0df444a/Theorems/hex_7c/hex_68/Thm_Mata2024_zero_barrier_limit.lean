-- Prove2me | Theorems.hex_7c.hex_68.Thm_Mata2024_zero_barrier_limit
-- name    : Mata2024.zero_barrier_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:18:41.169414+00:00
-- url     : https://prove2.me/theorems/7c6823b1-f05c-5969-8e45-3955b158b6f2
-- title:
--   Support: convergence to zero barrier in bounded variation
-- statement:
--   In bounded variation the barrier value tends to the zero-barrier value as positive barriers decrease to zero.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Proof of Lemma 2.4.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem zero_barrier_limit {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hbv : BV M) (x : ℝ) :
  Tendsto (fun b => barrierValue M q r β b x w) (𝓝[>] 0)
      (𝓝 (barrierValue M q r β 0 x w)) := by
  sorry

end Mata2024
