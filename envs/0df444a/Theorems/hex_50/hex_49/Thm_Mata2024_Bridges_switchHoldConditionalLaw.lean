-- Prove2me | Theorems.hex_50.hex_49.Thm_Mata2024_Bridges_switchHoldConditionalLaw
-- name    : Mata2024.Bridges.switchHoldConditionalLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:40:03.917387+00:00
-- url     : https://prove2.me/theorems/5049307a-da3a-5ef2-a2a4-805c1b518be2
-- title:
--   Holding-time law conditioned on a measurable chain history and destination
-- statement:
--   The history-restricted law is the corresponding exponential law scaled by the transition probability and the history event mass.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.switchHoldConditionalLaw {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j l : E) (hjl : j ≠ l) (n : ℕ)
    (A : Set ((Fin (n+1) → E) × (Fin n → ℝ≥0))) (hA : MeasurableSet A) :
    let P := S.Pmap i
    let pre : Set Ω := {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j}
    let ev : Set Ω := {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j ∧ S.state (n+1) ω = l}
    let hold (ω : Ω) : ℝ := S.hold n ω
    (P.restrict ev).map hold =
      (P pre * ENNReal.ofReal (S.rate j l / exitRate S j)) • expMeasure (exitRate S j) := by sorry
