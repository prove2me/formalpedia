-- Prove2me | Theorems.hex_6e.hex_58.Thm_Mata2024_Bridges_switchBarrierShiftAbove
-- name    : Mata2024.Bridges.switchBarrierShiftAbove
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:44:04.013932+00:00
-- url     : https://prove2.me/theorems/6e58c1fc-eabe-5d64-9855-50d454f5b78d
-- title:
--   Shift an above-barrier initial reserve by an initial dividend
-- statement:
--   Adding the excess to the time-zero dividend preserves the reserve, support and singularity, and adds that undiscounted initial amount to dividend cash.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.switchBarrierShiftAbove {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (b : E → ℝ) (hb : Barriers S b)
    (x y : ℝ) (hy : b i ≤ y) (hyx : y ≤ x) (π : Policy Ω) (hπ : IsSwitchBarrier S i b y π) :
    let ρ : Policy Ω := ⟨fun t ω => π.L t ω+(x-y),π.R⟩
    IsSwitchBarrier S i b x ρ ∧
      switchNPV S i ρ.L = switchNPV S i π.L + ENNReal.ofReal (x-y) := by sorry
