-- Prove2me | Theorems.hex_5e.hex_de.Thm_Mata2024_Bridges_switchEnvelopeSpecification
-- name    : Mata2024.Bridges.switchEnvelopeSpecification
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:11:52.076368+00:00
-- url     : https://prove2.me/theorems/5edecda3-8d22-513b-8fb4-838420ff86bc
-- title:
--   Integrable switching envelope bounds every past driver level
-- statement:
--   The geometric discounted segment sum controls the driver absolute value at all times before the current horizon.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchEnvelopeSpecification {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (i : E) :
    ∃ (a c : ℝ) (B : ℕ → Ω → ℝ≥0∞), 0 < a ∧ (∀ j, a ≤ S.q j ∧ S.q j ≤ c) ∧
      (∀ n, Measurable (B n)) ∧
      (∫⁻ ω, ∑' n, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))*B n ω ∂S.Pmap i) < ⊤ ∧
      (∀ᵐ ω ∂S.Pmap i, Measurable (fun t : ℝ => S.q (S.H t.toNNReal ω)) ∧
        (∀ t, discount S t ω ≤ Real.exp (-a*(t : ℝ))) ∧
        ∀ t u : ℝ≥0, u ≤ t → ENNReal.ofReal (|S.X u ω|) ≤
          ∑' n, if epoch S n ω ≤ t then B n ω else 0) := by sorry
