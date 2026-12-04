-- Prove2me | Theorems.hex_7f.hex_19.Thm_finiteRateLethalFirstPointTailMarkFactorisationV9
-- name    : finiteRateLethalFirstPointTailMarkFactorisationV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:49:35.509192+00:00
-- url     : https://prove2.me/theorems/7f195dcd-2d15-54ce-b89e-419f330f7a27
-- title:
--   The first point of the lethal component has the exponential survival and normalized mark law
-- statement:
--   For the finite-rate Poisson process of lethal excursions, the first mark belongs to B and arrives after t with probability exp(-t times the total lethal rate) times the normalized lethal mass of B. This is the positive-rate terminal comparison on the independent lethal restriction.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_c7.hex_e3.Thm_Kyprianou_Ch06_markedPoissonPositiveRateFirstMarkIndependence
import Theorems.hex_18.hex_48.Thm_Kyprianou_Ch06_markedPoissonFirstArrivalSurvivalAndRestriction
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem finiteRateLethalFirstPointTailMarkFactorisationV9
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (C : Ω → NNReal → Set E → Nat) (σ : Ω → WithTop NNReal) (J : Ω → Option E)
    (hPPP : IsMarkedPoissonPointProcess P ν C)
    (hσ : ∀ w, σ w = sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
       {t : NNReal | 0 < t ∧ 0 < C w t univ}))
    (hJ : ∀ᵐ w ∂P, (σ w = ⊤ → J w = none) ∧
      (σ w ≠ ⊤ → ∃ e : E, J w = some e ∧ 0 < C w ((σ w).untopD 0) {e}))
    (hp : 0 < ν univ) :
    ∀ t : NNReal, ∀ B : Set E, MeasurableSet B →
      P {w | (t : WithTop NNReal) < σ w ∧ J w ∈ Option.some '' B} =
        ENNReal.ofReal (Real.exp (-(ν univ).toReal * (t:ℝ))) * (ν B / ν univ) := by sorry
