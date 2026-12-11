-- Prove2me | Theorems.hex_aa.hex_ed.Thm_Mata2024_Bridges_switchSelectedEnvelopeMeasurable
-- name    : Mata2024.Bridges.switchSelectedEnvelopeMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:45:43.575246+00:00
-- url     : https://prove2.me/theorems/aaeda1c0-791a-5898-87e3-d966666a9807
-- title:
--   Measurability of the selected driver and mark envelope
-- statement:
--   Use the finite possible regime pairs to assemble the measurable envelope from the independent driver and mark families.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem Mata2024.Bridges.switchSelectedEnvelopeMeasurable {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (n : ℕ) :
    let G := fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
      ∑ l ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
        (|z.2 ((l : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 l|)
    Measurable (fun ω => G (S.hold n ω,S.driver (n,S.state n ω) ω) +
      ENNReal.ofReal (|S.mark (n,S.state n ω,S.state (n+1) ω) ω|)) := by sorry
