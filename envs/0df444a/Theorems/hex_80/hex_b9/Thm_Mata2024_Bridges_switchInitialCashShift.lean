-- Prove2me | Theorems.hex_80.hex_b9.Thm_Mata2024_Bridges_switchInitialCashShift
-- name    : Mata2024.Bridges.switchInitialCashShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:32:34.042749+00:00
-- url     : https://prove2.me/theorems/80b997cc-a40b-59ff-bec6-7a5d03a9f22c
-- title:
--   Discount an initial cash atom
-- statement:
--   Adding a nonnegative amount to a regulator at time zero adds that amount to its expected discounted cash.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_63.hex_ec.Thm_Noba2021_Bridges_initialAtomPolicyShift
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.switchInitialCashShift {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (i : E) [IsProbabilityMeasure (S.Pmap i)]
    (A : ℝ≥0 → Ω → ℝ) (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧
      0 ≤ A 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    switchNPV S i (fun t ω => A t ω+δ) = switchNPV S i A+ENNReal.ofReal δ := by sorry
