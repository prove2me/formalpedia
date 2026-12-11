-- Prove2me | Theorems.hex_65.hex_73.Thm_Mata2024_Bridges_transferSuffixValidEvent
-- name    : Mata2024.Bridges.transferSuffixValidEvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:40:45.911496+00:00
-- url     : https://prove2.me/theorems/657305d0-c43a-575d-93cf-a6af48659cc5
-- title:
--   Transfer Suffix Valid Event
-- statement:
--   Transfer Suffix Valid Event. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.transferSuffixValidEvent {Ω C U : Type} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace U]
    (P : Measure Ω) (T : Set Ω)
    (Y : Ω→C×U) (hmY : Measurable Y) (μ : Measure C) (ν : Measure U) [SFinite ν]
    (hLaw : (P.restrict T).map Y = μ.prod ν)
    (K : Set U) (hmK : MeasurableSet K) (hK : ν Kᶜ = 0) :
    ∀ᵐ ω ∂P.restrict T, (Y ω).2 ∈ K := by sorry
