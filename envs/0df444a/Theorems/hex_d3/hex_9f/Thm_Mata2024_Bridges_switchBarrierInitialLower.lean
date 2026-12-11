-- Prove2me | Theorems.hex_d3.hex_9f.Thm_Mata2024_Bridges_switchBarrierInitialLower
-- name    : Mata2024.Bridges.switchBarrierInitialLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:59.231606+00:00
-- url     : https://prove2.me/theorems/d39f5fd1-9805-5cbc-ba36-f3d127d4a2a9
-- title:
--   Exact reserve and absence of an initial dividend for a nonpositive start
-- statement:
--   Exact reserve and absence of an initial dividend for a nonpositive start. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchBarrierInitialLower {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (b : E → ℝ) (hb : Barriers S b)
    (y : ℝ) (hy : y ≤ 0) (π : Policy Ω) (hπ : IsSwitchBarrier S i b y π) :
    ∀ᵐ ω ∂S.Pmap i, switchReserve S y π 0 ω = 0 ∧ π.L 0 ω = 0 := by sorry
