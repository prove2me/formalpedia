-- Prove2me | Theorems.hex_c6.hex_75.Thm_Noba2021_Bridges_expectedSmoothedLowerCorrectionVanishes
-- name    : Noba2021.Bridges.expectedSmoothedLowerCorrectionVanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:36:49.454581+00:00
-- url     : https://prove2.me/theorems/c675857c-ef2b-53da-8c5d-64443e4eb601
-- title:
--   Expected lower cash correction vanishes as smoothing is removed
-- statement:
--   Continuous injection uses the endpoint derivative; atomic injection uses the original affine branch; the regulator total dominates both.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_52.hex_11.Thm_Noba2021_Bridges_smoothedLowerCashCorrectionVanishes
import Theorems.hex_0d.hex_15.Thm_Noba2021_Bridges_regulatorCellIntegralConverges
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.expectedSmoothedLowerCorrectionVanishes {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → Measure ℝ) (T q β : ℝ) (hq : 0 ≤ q) (hβ : 0≤β)
    (A : Ω → ℝ) (hA : Integrable A P)
    (hν : ∀ᵐ ω ∂P, ν ω (Ioc 0 T)<⊤ ∧ (ν ω (Ioc 0 T)).toReal ≤ A ω)
    (j : Ω → ℝ → ℝ) (hj : ∀ᵐ ω ∂P, ∀ᵐ s ∂(ν ω).restrict (Ioc 0 T), 0 ≤ j ω s)
    (w : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (hAff : ∀ x ≤ 0,w x=w 0+β*x)
    (hG : ∀ x, Tendsto (fun ε => G ε x) (𝓝[>] (0:ℝ)) (𝓝 (w x)))
    (hSlope : ∀ᵐ ω ∂P, ∀ᵐ s ∂(ν ω).restrict (Ioc 0 T), j ω s=0 →
        Tendsto (fun ε => deriv (G ε) 0) (𝓝[>] (0:ℝ)) (𝓝 β))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝[>] 0))
    (hLip : ∀ n, LipschitzWith ⟨β,hβ⟩ (G (ε n)))
    (hF : ∀ᵐ ω ∂P, Measurable (j ω)) :
    let C (n : ℕ) (ω : Ω) (s : ℝ) :=
      let k := j ω s
      Real.exp (-q*s)*((if k=0 then deriv (G (ε n)) 0 else (G (ε n) 0-G (ε n) (-k))/k)-β)
    (∀ n, AEStronglyMeasurable (fun ω => ∫ s in Ioc (0:ℝ) T,C n ω s ∂ν ω) P) →
    Tendsto (fun n => ∫ ω, ∫ s in Ioc (0:ℝ) T,C n ω s ∂ν ω ∂P) atTop (𝓝 0) := by sorry
