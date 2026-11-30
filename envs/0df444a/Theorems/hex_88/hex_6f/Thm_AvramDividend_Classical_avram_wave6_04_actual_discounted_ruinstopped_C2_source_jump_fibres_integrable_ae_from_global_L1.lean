-- Prove2me | Theorems.hex_88.hex_6f.Thm_AvramDividend_Classical_avram_wave6_04_actual_discounted_ruinstopped_C2_source_jump_fibres_integrable_ae_from_global_L1
-- name    : AvramDividend.Classical.avram_wave6_04_actual_discounted_ruinstopped_C2_source_jump_fibres_integrable_ae_from_global_L1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T00:11:31.763718+00:00
-- url     : https://prove2.me/theorems/886f4316-d118-4a7d-8e79-87cb90f490a0
-- title:
--   Original discounted controlled ruin-stopped nonlinear source jump kernel is pathwise absolutely integrable almost surely from true global occupation L1
-- statement:
--   For the literal original Levy intrinsic negative-jump counting measure NX and its actual sample space, the stopped discounted interior nonlinear C2 Taylor compensation kernel is integrable on NX(ω) for P-almost every sample path as soon as it is predictable measurable and integrable against the actual global source occupation M=P.bind K. The source right-continuous filtration lift and source kernel AEMeasurable are discharged by Proved source theorems. In contrast to integrability only of the scalar random integral, this certifies the pathwise jump integral itself. Physical generator compensation can discharge the two stated global L1 hypotheses separately under the explicit hFuture transport.
-- source:
--   Wave 6 Chat04 original prepayment source sample-fibre L1 bridge; uses Proved rightCont source lift, source occupation kernel measurability, and source intrinsic fibre Fubini.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_e5.hex_8a.Thm_AvramDividend_Classical_avram_wave5_04_source_rightCont_levy_lift
import Theorems.hex_fd.hex_94.Thm_AvramDividend_Classical_avram_wave5_02a_original_rightcont_predictable_kernel_measurable
import Theorems.hex_0b.hex_07.Thm_AvramDividend_Classical_avram_wave5_p1_original_intrinsic_jump_fibres_integrable_ae_of_global_l1

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave6_04_actual_discounted_ruinstopped_C2_source_jump_fibres_integrable_ae_from_global_L1
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime 𝓕.rightCont τ)
    (q : ℝ) (hq : 0 ≤ q) (T : ℝ≥0) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let K : Ω → @Measure ((ℝ≥0 × Ω) × ℝ)
        (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
          (inferInstance : MeasurableSpace ℝ)) := fun ω =>
      @Measure.map (ℝ≥0 × ℝ) ((ℝ≥0 × Ω) × ℝ)
        (inferInstance : MeasurableSpace (ℝ≥0 × ℝ))
        (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
          (inferInstance : MeasurableSpace ℝ))
        (fun p : ℝ≥0 × ℝ => ((p.1, ω), p.2)) (NX ω)
    let a : (ℝ≥0 × Ω) → ℝ := fun p =>
      (if p.1 ≤ T then Real.exp (-(q * (p.1 : ℝ))) else 0) *
      (if (p.1 : ℝ≥0∞) ≤ τ p.2 then (1 : ℝ) else 0)
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let J : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * J p
    let GW : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => a p.1 * HS p
    ∀ (M : @Measure ((ℝ≥0 × Ω) × ℝ)
        (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
          (inferInstance : MeasurableSpace ℝ)))
      (hM : M = P.bind K)
      (hGWm : Measurable[(@Prod.instMeasurableSpace _ _
        (𝓕.rightCont.predictable) (inferInstance : MeasurableSpace ℝ))] GW)
      (hGWi : Integrable GW M),
      ∀ᵐ ω ∂P, Integrable
        (fun p : ℝ≥0 × ℝ => GW ((p.1, ω), p.2)) (NX ω) := by sorry
