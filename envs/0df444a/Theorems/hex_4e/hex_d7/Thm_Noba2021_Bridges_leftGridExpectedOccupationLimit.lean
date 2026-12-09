-- Prove2me | Theorems.hex_4e.hex_d7.Thm_Noba2021_Bridges_leftGridExpectedOccupationLimit
-- name    : Noba2021.Bridges.leftGridExpectedOccupationLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:02.972085+00:00
-- url     : https://prove2.me/theorems/4ed74340-0957-5683-8ee8-eca802ef3a48
-- title:
--   Left grid expected occupations converge for bounded càdlàg paths
-- statement:
--   Use countably many discontinuities, uniform mesh geometry, and bounded convergence to turn generator sums into expected occupation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
import Theorems.hex_90.hex_5f.Thm_Noba2021_Bridges_uniformGridSampleIntegral
import Theorems.hex_9b.hex_86.Thm_Noba2021_Bridges_cadlagCountableDiscontinuitiesReal
import Theorems.hex_f8.hex_2a.Thm_Noba2021_Bridges_expectedCompactOccupationConvergence
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Noba2021.Bridges.leftGridExpectedOccupationLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T C : ℝ) (hT : 0<T) (hC : 0≤C)
    (g : Ω → ℝ → ℝ) (hm : ∀ s, Measurable (fun ω => g ω s))
    (hB : ∀ᵐ ω ∂P, ∀ s∈Icc (0:ℝ) T, |g ω s|≤C)
    (hPath : ∀ᵐ ω ∂P, (∀ s, ContinuousWithinAt (g ω) (Ici s) s) ∧
       (∀ s, ∃ l : ℝ, Tendsto (g ω) (𝓝[<] s) (𝓝 l))) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    Tendsto (fun n => δ n*(∑ i ∈ Finset.range (n+1),∫ ω, g ω ((i:ℝ)*δ n) ∂P)) atTop
      (𝓝 (∫ ω, ∫ s in Ioc (0:ℝ) T, g ω s ∂(volume : Measure ℝ) ∂P)) := by sorry
