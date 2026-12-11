-- Prove2me | Theorems.hex_aa.hex_23.Thm_Mata2024_Bridges_discountedSinglePolicyContinuationIntegrable
-- name    : Mata2024.Bridges.discountedSinglePolicyContinuationIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:54.853105+00:00
-- url     : https://prove2.me/theorems/aa23dd6a-c1b2-5f0c-8160-11f7e8e0335c
-- title:
--   Discounted Single Policy Continuation Integrable
-- statement:
--   Discounted Single Policy Continuation Integrable. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.discountedSinglePolicyContinuationIntegrable {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Integrable (M.X 1) P)
    (ρ : Policy Ω) (x q : ℝ) (hq : 0 < q) (hρ : Admissible M q x ρ)
    (J : Measure ℝ) [IsProbabilityMeasure J] (hJ : Integrable id J)
    (w : ℝ→ℝ) (hmw : Measurable w) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hW : ∀ z, |w z| ≤ a+b*|z|)
    (B : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmB : Measurable B)
    (hB : ∀ᵐ ω ∂P, ∀ T > (0:ℝ≥0),
      B (T,fun t => M.X t ω) =
        x+M.X T ω-leftLim (fun s : ℝ => ρ.L s.toNNReal ω) (T:ℝ)+
        leftLim (fun s : ℝ => ρ.R s.toNNReal ω) (T:ℝ))
    (X : Ω×ℝ≥0→ℝ) (hmX : Measurable X) (hX : ∀ᵐ ω ∂P, ∀ t, X (ω,t) = M.X t ω)
    (R : Ω×ℝ≥0→ℝ) (hmR : Measurable R) (hR : ∀ᵐ ω ∂P, ∀ t, R (ω,t) = ρ.R t ω) :
    let Dlaw := P.map (fun ω t => M.X t ω)
    Integrable (fun z : ℝ×(ℝ≥0→ℝ)×ℝ =>
      Real.exp (-q*z.1)*w (B (z.1.toNNReal,z.2.1)+z.2.2))
      ((volume.restrict (Ici (0:ℝ))).prod (Dlaw.prod J)) := by sorry
