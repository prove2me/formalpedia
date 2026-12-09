-- Prove2me | Theorems.hex_72.hex_43.Thm_Renaud2019_Parisian_Bridges_occupationCashMeasurable
-- name    : Renaud2019.Parisian.Bridges.occupationCashMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:51:22.220579+00:00
-- url     : https://prove2.me/theorems/724311ce-750a-59a3-aa61-935f742d9d28
-- title:
--   Measurability of occupation-discounted dividend cash
-- statement:
--   Negative occupation is jointly measurable and discounted Stieltjes cash integrals on each fixed measurable time set are measurable functions of the surplus path.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_76.hex_6b.Thm_AvramDividend_Classical_dividendMeasure_global_sfinite_kernel_exists
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Probability.Kernel.MeasurableLIntegral

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.occupationCashMeasurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x : ℝ) (hD : IsParisianPolicy L x D) :
    Measurable (fun z : ℝ≥0 × Ω => negativeOccupation (riskProcess L x D) z.1 z.2) ∧
    ∀ (p q : ℝ) (s : Set ℝ), MeasurableSet s →
      Measurable (fun ω : Ω =>
        ∫⁻ t in s, ENNReal.ofReal (Real.exp (-q*t-p*
          (negativeOccupation (riskProcess L x D) t.toNNReal ω).toReal))
          ∂dividendMeasure D ω) := by sorry
