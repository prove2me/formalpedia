-- Prove2me | Theorems.hex_cd.hex_70.Thm_Mata2024_Bridges_switchBarrierShiftBelow
-- name    : Mata2024.Bridges.switchBarrierShiftBelow
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.330847+00:00
-- url     : https://prove2.me/theorems/cd70f453-618d-5e0a-b63b-be30cb670d41
-- title:
--   Negative initial reserve corrected by a single immediate capital injection
-- statement:
--   Negative initial reserve corrected by a single immediate capital injection. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchBarrierShiftBelow {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (b : E → ℝ) (hb : Barriers S b)
    (x y : ℝ) (hy : y ≤ 0) (hyx : x ≤ y) (π : Policy Ω) (hπ : IsSwitchBarrier S i b y π) :
    let ρ : Policy Ω := ⟨π.L,fun t ω => π.R t ω+(y-x)⟩
    IsSwitchBarrier S i b x ρ ∧
      switchNPV S i ρ.R = switchNPV S i π.R + ENNReal.ofReal (y-x) := by sorry
