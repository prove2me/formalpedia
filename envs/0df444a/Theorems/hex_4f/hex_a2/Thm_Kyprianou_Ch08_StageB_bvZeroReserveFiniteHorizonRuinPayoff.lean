-- Prove2me | Theorems.hex_4f.hex_a2.Thm_Kyprianou_Ch08_StageB_bvZeroReserveFiniteHorizonRuinPayoff
-- name    : Kyprianou.Ch08.StageB.bvZeroReserveFiniteHorizonRuinPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:43:01.153367+00:00
-- url     : https://prove2.me/theorems/4fa2d8ca-d5a3-598f-ad29-e5a62d75edeb
-- title:
--   Finite-horizon discounted exponential ruin payoff
-- statement:
--   For a spectrally negative positive-drift bounded-variation Lévy reserve started at zero, the exponentially weighted payoff at strict ruin by a deterministic horizon equals the predictable integral of the crossing-jump mark on the physical clock. The crossing kernel is evaluated at the genuine left-limit reserve and uses the inclusive pre-ruin mask.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_b6.hex_fd.Thm_AvramDividend_Classical_originalLevyNonnegativeStoppedMarkCompensation
import Theorems.hex_bd.hex_95.Thm_Kyprianou_Ch08_StageB_bvZeroReserveUniqueStoppedRuinJump
import Theorems.hex_1c.hex_08.Thm_Kyprianou_Ch08_StageB_markedProductIntegralOfClockAgreement
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Theorems.hex_c8.hex_d5.Thm_Kyprianou_Ch04_exercise41PositiveDepartureV7
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- Finite-time exponential ruin reward for a positive-drift,
    bounded-variation spectrally negative Lévy process. -/

theorem Kyprianou.Ch08.StageB.bvZeroReserveFiniteHorizonRuinPayoff {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F) [SFinite X.ν]
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (hY : Measurable (fun p : ℝ≥0 × Ω => X.X p.1 p.2)) :
    let τ : Ω → WithTop ℝ≥0 := fun w => sInf
      {t | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ X.X u w < 0}
    let L : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim (fun u => X.X u p.2) p.1
    Measurable[F.rightCont.predictable] L →
    MeasurableSet[F.rightCont.predictable]
      {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} →
    ∀ (q c : ℝ) (H : ℝ≥0),
      (∫⁻ w, if τ w ≤ (H : WithTop ℝ≥0) then
          ENNReal.ofReal (Real.exp (-q * (((τ w).untopD 0 : ℝ≥0) : ℝ) +
            c * X.X ((τ w).untopD 0) w)) else 0 ∂P) =
      ∫⁻ t in Iic H,
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
        (∫⁻ w, if (t : WithTop ℝ≥0) ≤ τ w then
            ∫⁻ z in Iio (-L (t,w)), ENNReal.ofReal (Real.exp (c * (L (t,w) + z))) ∂X.ν
          else 0 ∂P)
        ∂(((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal) := by sorry
