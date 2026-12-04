-- Prove2me | Theorems.hex_9c.hex_4d.Thm_actualLadderPotentialRealLaplaceFromComplexExponentV1
-- name    : actualLadderPotentialRealLaplaceFromComplexExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:47:08.65714+00:00
-- url     : https://prove2.me/theorems/9c4d8e3e-87b2-5bc2-a66c-c2d6f0b4011c
-- title:
--   Reciprocal real Laplace transform of the actual ladder potential
-- statement:
--   The time-height potential of the actual surviving inverse maximum clock has real Laplace transform equal to the reciprocal of its bivariate exponent on the nonnegative real quadrant. The exponent is real and nonnegative there.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, normalized ladder potentials

import Mathlib
import Theorems.hex_f5.hex_55.Thm_Kyprianou_Ch06_WorkerC_measurableInverseJoint
import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Theorems.hex_64.hex_e1.Thm_integratedKilledSemigroupTestLaplaceV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem actualLadderPotentialRealLaplaceFromComplexExponentV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (U : Measure (NNReal × ℝ))
    (hX : IsRealLevyProcess P X) (hLm : ∀ t, Measurable (L t))
    (hMono : ∀ᵐ w ∂P, Monotone (fun r => L r w))
    (hU : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum X (t.untopD 0) w) ∈ B} ∂volume)
    (kappa : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp
          (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b)) :
    let cast : NNReal × ℝ → ℝ × ℝ := fun z => ((z.1 : ℝ),z.2)
    ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      let k := kappa (↑a : ℂ) (↑b : ℂ)
      k = (↑k.re : ℂ) ∧ 0 ≤ k.re ∧
        (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂(Measure.map cast U)) =
          (ENNReal.ofReal k.re)⁻¹ := by sorry
