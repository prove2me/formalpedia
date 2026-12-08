-- Prove2me | Theorems.hex_75.hex_94.Thm_Noba2018_Periodic_Bridges_classicalStoppedSmoothBudgetOfSourceMesh
-- name    : Noba2018.Periodic.Bridges.classicalStoppedSmoothBudgetOfSourceMesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T21:03:36.033482+00:00
-- url     : https://prove2.me/theorems/7594b070-862a-5c29-8830-aeec30af1a00
-- title:
--   Stopped Smooth Classical Dividend Budget from Source Mesh
-- statement:
--   Combine the true source mesh, the funded stopped payment mesh, and the exact classical terminal and Stieltjes cash limits.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Theorems.hex_9c.hex_84.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMeasurable
import Theorems.hex_7e.hex_8c.Thm_Noba2018_Periodic_Bridges_classicalFrozenCashMeshTendsto
import Theorems.hex_2e.hex_b8.Thm_Noba2018_Periodic_Bridges_classicalFrozenTerminalMeshTendsto
import Theorems.hex_49.hex_7d.Thm_Noba2018_Periodic_Bridges_classicalFrozenMeshLossBudget
import Theorems.hex_52.hex_32.Thm_Noba2018_Periodic_Bridges_classicalExpectedBudgetFromMeshLimits
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Topology AvramDividend.Classical Noba2018.Periodic.Bridges
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Actual no-Standing terminal and Stieltjes cash budget from the
true-source rows. The only stochastic premise is the integrable source
row limit with nonpositive mean (supplied by the discounted increment
expansion); the payout and terminal are handled exactly at the given clock. -/

theorem Noba2018.Periodic.Bridges.classicalStoppedSmoothBudgetOfSourceMesh (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R q M : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hD : IsAdmissible X x D) (θ : Ω → ℝ≥0) (hθm : Measurable θ)
    (hθ : ∀ ω, (θ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ ω t, t ≤ θ ω → x + X.X t ω ≤ R)
    (w : ℝ → ℝ) (hw : Differentiable ℝ w) (hMono : Monotone w)
    (hw' : ∀ z ∈ Icc 0 (R+δ), 1 ≤ deriv w z) (hM : ∀ z, ‖w z‖ ≤ M)
    (u : ℕ → ℕ → ℝ≥0) (k : ℕ → Ω → ℕ) (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0))
    (hkm : ∀ m, Measurable (k m)) (hu : ∀ m, Monotone (u m)) (hu0 : ∀ m, u m 0 = 0)
    (hCover : ∀ m ω, θ ω ≤ u m (k m ω))
    (hAct : ∀ m ω i, i < k m ω → u m i < θ ω)
    (hW : ∀ m i, u m (i+1) ≤ u m i + Δ m)
    (hSource :
      let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
      let U := fun t ω => x + δ + X.X t ω - rightLimit D t ω
      let S := fun m ω => ∑ i ∈ Finset.range (k m ω),
        (E (u m (i+1)) * w (x + δ + X.X (u m (i+1)) ω - rightLimit D (u m i) ω) -
          E (u m i)*w (U (u m i) ω))
      (∀ m, Integrable (S m) P) ∧ ∃ c ≤ 0,
        Tendsto (fun m => ∫ ω, S m ω ∂P) atTop (𝓝 c)) :
    let A := fun t ω => classicalFrozenPaid X D x ω (θ ω) t
    let T := fun ω => Real.exp (-q * (θ ω : ℝ)) * w (x + δ + X.X (θ ω) ω - A (θ ω) ω)
    let C := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-q*t)) ∂(dividendMeasure D ω)).toReal
    Integrable T P ∧ Integrable C P ∧ (∫ ω, T ω + C ω ∂P) ≤ w (x+δ) := by sorry
