-- Prove2me | Theorems.hex_9e.hex_60.Thm_Noba2021_Bridges_independentFirstMarkRenewalIntegrals
-- name    : Noba2021.Bridges.independentFirstMarkRenewalIntegrals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:14:32.566354+00:00
-- url     : https://prove2.me/theorems/9e607930-0472-5ccb-ae02-07ebb23d0722
-- title:
--   Independent first-mark product splits into the higher-discount head and pre-exit occupation tail
-- statement:
--   Combine the exponential survival integral with marked continuation via Fubini, using the exact factorized law.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.independentFirstMarkRenewalIntegrals {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q r : ℝ) (hq : 0<q) (hr : 0<r)
    (U D : Ω → WithTop ℝ≥0) (hU : Measurable U) (hD : Measurable D)
    (S : Ω → Set ℝ) (hS : ∀ ω, MeasurableSet (S ω))
    (H : Ω → ℝ → ℝ → ℝ) (hH : ∀ ω s z,H ω s z∈Icc (0:ℝ) 1)
    (hm : Measurable (fun p : Ω×(ℝ×ℝ) =>
      (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1)) :
    let M₀ (p : Ω×(ℝ×ℝ)) := if U p.1<D p.1 ∧ U p.1≠⊤ ∧ (↑((U p.1).untopD 0):ℝ)<p.2.1
      then disc q (U p.1) else 0
    let M₁ (p : Ω×(ℝ×ℝ)) := (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1
    (∫ p,M₀ p+M₁ p ∂(P.prod ((expMeasure r).prod μ))) =
      (∫ ω,if U ω<D ω then disc (q+r) (U ω) else 0 ∂P) +
      r*(∫ ω, ∫ s in Ici (0:ℝ)∩S ω,
        Real.exp (-(q+r)*s)*(∫ z,H ω s z ∂μ) ∂(volume : Measure ℝ) ∂P) := by sorry
