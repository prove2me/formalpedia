-- Prove2me | Theorems.hex_4b.hex_e4.Thm_Mata2024_Bridges_switchFirstLegObservation
-- name    : Mata2024.Bridges.switchFirstLegObservation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:12.02626+00:00
-- url     : https://prove2.me/theorems/4be42bf6-21fa-50d6-b49d-5daeb41d779f
-- title:
--   Switch First Leg Observation
-- statement:
--   Switch First Leg Observation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.switchFirstLegObservation {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    ∀ᵐ ω ∂S.Pmap i, ∀ t : ℝ≥0, t < S.hold 0 ω →
      (S.X t ω,S.H t ω) = (S.driver (0,i) ω t,i) := by sorry
