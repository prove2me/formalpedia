-- Prove2me | Theorems.hex_86.hex_23.Thm_Mata2024_Bridges_switchFirstLegCashTransfer
-- name    : Mata2024.Bridges.switchFirstLegCashTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.443829+00:00
-- url     : https://prove2.me/theorems/86236f0f-d9c7-5e97-9b2d-8a0a21fa53c9
-- title:
--   Switch First Leg Cash Transfer
-- statement:
--   Switch First Leg Cash Transfer. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchFirstLegCashTransfer {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (A B : ℝ≥0→Ω→ℝ)
    (g : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hg : Measurable g)
    (ha : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧
      ∀ t < S.hold 0 ω,A t ω = g (t,S.driver (0,i) ω))
    (hb : ∀ᵐ ω ∂S.Psingle i, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧
      ∀ t,B t ω = g (t,fun s => (S.single i).X s ω)) :
    stoppedNPV (S.Pmap i) (S.q i) A (S.hold 0) =
      ∫⁻ ω,discountedIntegral (S.q i+exitRate S i) (fun t => B t ω) ∂S.Psingle i := by sorry
