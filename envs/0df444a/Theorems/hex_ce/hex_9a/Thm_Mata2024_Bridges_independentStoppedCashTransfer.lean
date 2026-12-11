-- Prove2me | Theorems.hex_ce.hex_9a.Thm_Mata2024_Bridges_independentStoppedCashTransfer
-- name    : Mata2024.Bridges.independentStoppedCashTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:19.987907+00:00
-- url     : https://prove2.me/theorems/ce9a2035-e2c1-5eda-b51e-67771471da48
-- title:
--   Independent Stopped Cash Transfer
-- statement:
--   Independent Stopped Cash Transfer. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.independentStoppedCashTransfer {Ω Γ U : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace U]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure P]
    (X : Ω→U) (Y : Γ→U) (T : Ω→ℝ≥0)
    (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T) (hI : IndepFun T X P)
    (hLaw : P.map X = Q.map Y)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (hTail : ∀ t : ℝ≥0, P {ω | t < T ω} = ENNReal.ofReal (Real.exp (-r*(t:ℝ))))
    (A : ℝ≥0→Ω→ℝ) (B : ℝ≥0→Γ→ℝ) (g : ℝ≥0×U→ℝ) (hmG : Measurable g)
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧ ∀ t < T ω, A t ω = g (t,X ω))
    (hB : ∀ᵐ ω ∂Q, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧ ∀ t, B t ω = g (t,Y ω)) :
    stoppedNPV P q A T = ∫⁻ ω,discountedIntegral (q+r) (fun t => B t ω) ∂Q := by sorry
