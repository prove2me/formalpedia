-- Prove2me | Theorems.hex_a3.hex_aa.Thm_Noba2021_Bridges_modelAlternatingCountMoments
-- name    : Noba2021.Bridges.modelAlternatingCountMoments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:42:37.114471+00:00
-- url     : https://prove2.me/theorems/a3aa3e5f-5ff9-5010-b1f2-8a6f38eaabe3
-- title:
--   Actual discounted and locally finite alternating clock counts
-- statement:
--   Apply the signed strong Markov discount identities to the alternating reflected stops. The discount factors yield the explicit finite geometric totals, and both clocks escape every finite horizon.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_4c.Thm_Noba2021_Bridges_alternatingBarrierDiscountLaws
import Theorems.hex_79.hex_65.Thm_Noba2021_Bridges_clockOrderFromRestartDisplacement
import Theorems.hex_f5.hex_96.Thm_Noba2021_Bridges_discountedBarrierDenominator
import Theorems.hex_8a.hex_a0.Thm_Noba2021_Bridges_renewalBarrierCycleValues
import Theorems.hex_bd.hex_f2.Thm_Noba2021_Bridges_expectedDiscountedRenewalMass
import Theorems.hex_ed.hex_8e.Thm_Noba2021_Bridges_discountedRenewalLocallyFinite
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.modelAlternatingCountMoments {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0 < q) (ha : 0 < a) :
    let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    let D0 := 1-nu M q a*nuX M q 0 a
    ∃ U D : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsStoppingTime F (U n) ∧ IsStoppingTime F (D n)) ∧ U 0 = firstAbove (lower M x) a ∧
      (∀ n, (∀ ω, U n ω = ⊤ → D n ω = ⊤) ∧ (∀ ω, D n ω = ⊤ → U (n+1) ω = ⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω = (s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
          (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω = (s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L)) ∧
      Summable (fun n => ∫ ω, disc q (U n ω) ∂P) ∧
      Summable (fun n => ∫ ω, disc q (D n ω) ∂P) ∧
      (∑' n, ∫ ω, disc q (U n ω) ∂P) = nuX M q x a / D0 ∧
      (∑' n, ∫ ω, disc q (D n ω) ∂P) = nuX M q x a * nu M q a / D0 ∧
      (∀ᵐ ω ∂P, (∀ n, U n ω ≤ D n ω ∧ D n ω ≤ U (n+1) ω) ∧
        ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N,
          (t:WithTop ℝ≥0) < U n ω ∧ (t:WithTop ℝ≥0) < D n ω) := by sorry
