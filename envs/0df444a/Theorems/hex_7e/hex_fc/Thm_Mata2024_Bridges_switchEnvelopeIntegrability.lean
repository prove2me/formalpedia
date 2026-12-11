-- Prove2me | Theorems.hex_7e.hex_fc.Thm_Mata2024_Bridges_switchEnvelopeIntegrability
-- name    : Mata2024.Bridges.switchEnvelopeIntegrability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:45:09.871254+00:00
-- url     : https://prove2.me/theorems/7efc25ce-ca76-566f-bff4-c09615ef2976
-- title:
--   Summable expected discounted regime envelopes
-- statement:
--   Sum the finite regime-pair constants and geometric epoch discounts to control the switching driver and transition marks.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem Mata2024.Bridges.switchEnvelopeIntegrability {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (i : E) (a : ℝ) (ha : 0 < a) :
    let G := fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
      ∑ l ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
        (|z.2 ((l : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 l|)
    let W := fun (n : ℕ) (ω : Ω) => ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
    let B := fun (n : ℕ) (ω : Ω) => G (S.hold n ω,S.driver (n,S.state n ω) ω) +
      ENNReal.ofReal (|S.mark (n,S.state n ω,S.state (n+1) ω) ω|)
    (∀ n, Measurable (B n)) ∧ (∫⁻ ω, ∑' n, W n ω * B n ω ∂S.Pmap i) < ⊤ := by sorry
