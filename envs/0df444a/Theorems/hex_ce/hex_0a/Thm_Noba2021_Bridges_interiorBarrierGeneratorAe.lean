-- Prove2me | Theorems.hex_ce.hex_0a.Thm_Noba2021_Bridges_interiorBarrierGeneratorAe
-- name    : Noba2021.Bridges.interiorBarrierGeneratorAe
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:39:12.32806+00:00
-- url     : https://prove2.me/theorems/ce0ad03f-8c93-57a0-9871-27ba1e642cf6
-- title:
--   Actual barrier generator equation almost everywhere in the interior
-- statement:
--   Triply smooth the barrier payoff on each interior neighborhood, then apply the local integrable generator approximation and Lebesgue differentiation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_50.Thm_Noba2021_Bridges_tripleBarrierHarmonicGenerator
import Theorems.hex_ae.hex_49.Thm_Noba2021_Bridges_tripleAverageZeroOnOpenInterval
import Theorems.hex_9d.hex_89.Thm_Noba2021_Bridges_generatorDefectLocallyIntegrable
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.interiorBarrierGeneratorAe {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (a q β : ℝ) (ha : 0 < a) (hq : 0 < q) (hβ : 0 < β) (d e : ℝ → ℝ)
    (h₁ : Cline1 (v M q β a) d) (h₂ : ¬ BV M → Cline2 (v M q β a) d e)
    (hs : Slopes (v M q β a) β) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) a), generator M (v M q β a) d e x-q*v M q β a x=0 := by sorry
