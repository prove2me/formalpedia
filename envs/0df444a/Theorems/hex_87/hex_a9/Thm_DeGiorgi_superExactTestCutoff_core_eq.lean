-- Prove2me | Theorems.hex_87.hex_a9.Thm_DeGiorgi_superExactTestCutoff_core_eq
-- name    : DeGiorgi.superExactTestCutoff_core_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:08:57.617813+00:00
-- url     : https://prove2.me/theorems/87a92ed8-f4c6-59f8-8052-a27cefacb884
-- title:
--   De Giorgi: super Exact Test Cutoff core eq
-- statement:
--   The De Giorgi construction uses the super Exact Test Cutoff core eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1002-L1078
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1002-L1078

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.superExactTestCutoff_core_eq
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {ε a Cη : ℝ}
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_support_unit : tsupport η ⊆ Metric.ball (0 : E) 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x) :
    let hwφ := superExactTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (s := 1) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_support_unit
    let ψ := fun x => superExactShiftPow ε a (u x)
    let Equad := bilinFormIntegrandOfCoeff A.1 hu1 hu1
    let crossInner : E → ℝ := fun x =>
      (2 * η x * ψ x) *
        inner ℝ (matMulE (A.1.a x) (hu1.weakGrad x)) (superFderivVec η x)
    let coreIntegrand : E → ℝ := fun x =>
      η x ^ 2 * deriv (superExactShiftReg ε a) (u x) * Equad x + crossInner x
    ∀ x, coreIntegrand x = bilinFormIntegrandOfCoeff A.1 hu1 hwφ x := by sorry
