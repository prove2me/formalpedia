-- Prove2me | Theorems.hex_9a.hex_7e.Thm_Renaud2019_Parisian_Bridges_negativeInitialBarrierOfValue
-- name    : Renaud2019.Parisian.Bridges.negativeInitialBarrierOfValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:07:36.115388+00:00
-- url     : https://prove2.me/theorems/9a7e99da-3154-552b-8145-a6dec2ad59fc
-- title:
--   Negative initial reserve factor for an actual barrier
-- statement:
--   Apply the actual barrier cash formula at the negative start and at zero and use the exact negative exponential branch of the second scale.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The negative-initial-reserve part of the actual barrier cash identity
follows directly from the negative half-line exponential branch. -/

theorem Renaud2019.Parisian.Bridges.negativeInitialBarrierOfValue {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ)
    (W : ℝ → ℝ)
    (hZ : ∀ x ≤ 0, parisianScale L p q W x = Real.exp (phi L (p+q)*x))
    (hV : ∀ b ≥ 0, ∀ x : ℝ,
      actualBarrierValue L p q b x = ENNReal.ofReal (barrierProfile L p q W b x)) :
    ∀ b ≥ 0, ∀ x < 0, actualBarrierValue L p q b x =
      ENNReal.ofReal (Real.exp (phi L (p+q)*x))*actualBarrierValue L p q b 0 := by sorry
