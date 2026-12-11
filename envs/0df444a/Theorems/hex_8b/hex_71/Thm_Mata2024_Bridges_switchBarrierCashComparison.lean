-- Prove2me | Theorems.hex_8b.hex_71.Thm_Mata2024_Bridges_switchBarrierCashComparison
-- name    : Mata2024.Bridges.switchBarrierCashComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:15:41.038763+00:00
-- url     : https://prove2.me/theorems/8b71724a-c789-5e12-b571-e28ac0a0e9bb
-- title:
--   Pathwise comparison of switching barrier cash and reserves
-- statement:
--   Pathwise comparison of switching barrier cash and reserves. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchBarrierCashComparison {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x y : ℝ) (hxy : x ≤ y) (b : E → ℝ) (hb : Barriers S b)
    (π ρ : Policy Ω) (hπ : IsSwitchBarrier S i b x π) (hρ : IsSwitchBarrier S i b y ρ) :
    ∀ᵐ ω ∂S.Pmap i, ∀ t,
      π.L t ω ≤ ρ.L t ω ∧ ρ.R t ω ≤ π.R t ω ∧
      switchReserve S x π t ω ≤ switchReserve S y ρ t ω := by sorry
