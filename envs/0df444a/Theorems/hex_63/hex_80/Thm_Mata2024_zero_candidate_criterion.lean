-- Prove2me | Theorems.hex_63.hex_80.Thm_Mata2024_zero_candidate_criterion
-- name    : Mata2024.zero_candidate_criterion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:17:50.265483+00:00
-- url     : https://prove2.me/theorems/6380c687-21c0-5593-a068-987e2c509774
-- title:
--   Remark 2.4: necessary zero-barrier inequality
-- statement:
--   With bounded variation, nonnegative adjusted drift and finite negative jump intensity $\lambda$, the zero-barrier criterion equals $(\beta\lambda+rw'_+(0))/(q+r+\lambda)$. A zero candidate implies the corresponding nonpositive inequality.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Remark 2.4, equation (2.10).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem zero_candidate_criterion {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hbv : BV M) (hd : 0 ≤ adjustedDrift M) (hf : M.ν (Iio 0) < ⊤) :
  let intensity := (M.ν (Iio 0)).toReal;
    g M (q+r) r β w 0 = (β*intensity+r*rightSlope w 0)/(q+r+intensity) ∧
    (candidate M (q+r) r β w = 0 → intensity*(β-1)-(q+r)+r*rightSlope w 0 ≤ 0) := by
  sorry

end Mata2024
