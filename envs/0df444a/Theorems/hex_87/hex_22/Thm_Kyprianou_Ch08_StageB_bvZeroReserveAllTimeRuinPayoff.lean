-- Prove2me | Theorems.hex_87.hex_22.Thm_Kyprianou_Ch08_StageB_bvZeroReserveAllTimeRuinPayoff
-- name    : Kyprianou.Ch08.StageB.bvZeroReserveAllTimeRuinPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:46:08.070246+00:00
-- url     : https://prove2.me/theorems/8722ef60-48a9-5b51-b15d-8ddccd841c17
-- title:
--   All-time discounted exponential ruin payoff for actual bounded-variation reserve
-- statement:
--   For a positive-drift bounded-variation spectrally negative Lévy reserve started at zero, the discounted exponential ruin payoff at the nonnegative Laplace root equals the exponentially tilted first negative jump moment divided by the physical drift. The identity uses the matching Chapter 8 model and its actual scale family.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_4f.hex_a2.Thm_Kyprianou_Ch08_StageB_bvZeroReserveFiniteHorizonRuinPayoff
import Theorems.hex_ab.hex_f2.Thm_Kyprianou_Ch08_StageB_strictKilledOccupationIntegratesInclusiveLeftLimit
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Theorems.hex_39.hex_c8.Thm_Kyprianou_Ch08_StageB_bvZeroReserveEsscherKilledJumpKernel
import Theorems.hex_4b.hex_76.Thm_Kyprianou_Ch02_cadlagNNRealDiscontinuitiesCountableV1
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical Kyprianou.Ch08
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch08.StageB.bvZeroReserveAllTimeRuinPayoff {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F) [SFinite X.ν]
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (D : SpectrallyNegativeModel Ω P)
    (hD : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hEq : ∀ᵐ w ∂P, ∀ t, X.X t w = D.X t w)
    (hν : X.ν = D.triplet.levyMeasure)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X.X p.1 p.2))
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q : ℝ) (hq : 0 ≤ q) :
    let τ : Ω → WithTop ℝ≥0 := tauMinus X.X 0
    let L : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim (fun u => X.X u p.2) p.1
    let c := Phi ψ q
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    Measurable τ →
    Measurable[F.rightCont.predictable] L →
    MeasurableSet[F.rightCont.predictable] {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} →
    (∫⁻ w, if τ w = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-q * (((τ w).untopD 0 : ℝ≥0) : ℝ) +
          c * X.X ((τ w).untopD 0) w)) ∂P) =
      ENNReal.ofReal d⁻¹ *
        ∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (c * z)) *
          ENNReal.ofReal (-z) ∂D.triplet.levyMeasure := by sorry
