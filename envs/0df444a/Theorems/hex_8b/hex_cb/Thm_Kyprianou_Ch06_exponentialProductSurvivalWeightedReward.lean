-- Prove2me | Theorems.hex_8b.hex_cb.Thm_Kyprianou_Ch06_exponentialProductSurvivalWeightedReward
-- name    : Kyprianou.Ch06.exponentialProductSurvivalWeightedReward
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:04:20.014538+00:00
-- url     : https://prove2.me/theorems/8bcbd143-1045-52a3-834c-baadace5d4ba
-- title:
--   Integrating bounded rewards over an independent exponential survival horizon
-- statement:
--   For an almost surely measurable extended nonnegative time and a measurable bounded nonnegative reward, integration on the independent exponential product space with a strict survival indicator is the expected discounted reward, zero at infinite time.
-- source:
--   Kyprianou (2006), Chapter 6 exponential killing and geometric ladder mesh.

import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem exponentialProductSurvivalWeightedReward {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (T : Omega → WithTop NNReal) (W : Omega → ℝ)
    (hT : AEMeasurable T P) (hW : AEMeasurable W P)
    (hB : ∀ᵐ w ∂P, 0 ≤ W w ∧ W w ≤ 1)
    (p : ℝ) (hp : 0 < p) :
    (∫ z : Omega × ℝ, if T z.1 < (z.2.toNNReal:WithTop NNReal)
      then W z.1 else 0 ∂P.prod (expMeasure p)) =
      ∫ w, if T w = ⊤ then 0 else Real.exp (-p*(((T w).untopD (0:NNReal):NNReal):ℝ))*W w ∂P := by
  sorry
end Kyprianou.Ch06
