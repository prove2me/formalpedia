-- Prove2me | Theorems.hex_d7.hex_9c.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_stopped_Taylor_intrinsic_canonical_compensated_L1_limit
-- name    : AvramDividend.Classical.avram_wave6_02_actual_discounted_stopped_Taylor_intrinsic_canonical_compensated_L1_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T23:47:17.370193+00:00
-- url     : https://prove2.me/theorems/d79ce648-d2e9-4211-89d4-86255a746880
-- title:
--   Actual discounted ruin-stopped intrinsic compensated jump bands converge in L1 to canonical full-source isometric stochastic term
-- statement:
--   For literal original X intrinsic jump NX, controlled D, GW=discount times inclusive stopped C2 Taylor kernel and explicit original hIso/hZero/hSource, all finite-band compensated source sums converge in ordinary L1(P) absolute integral to the uniquely defined full-source isometry I(hML.toLp GW), which is P-integrable and centered. No band-dependent existential limit remains, enabling Chat06's stopped stochastic expectation cancellation.
-- source:
--   The proven exact intrinsic compensated source-band L1 convergence gives an existential Llimit. The proven original-space canonical isometric L2 limit shows the same sequence converges to I(hML.toLp GW), so Hausdorff uniqueness identifies them. Substitute into actual compensated absolute error, inherit integrability from Lp2(P) and zero mean from hZero.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_82.hex_04.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_stopped_Taylor_real_compensated_bands_L1_converge
import Theorems.hex_54.hex_e7.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_stopped_Taylor_canonical_Lp2_isometric_limit
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave6_02_actual_discounted_stopped_Taylor_intrinsic_canonical_compensated_L1_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (q : ℝ) (hq : 0 ≤ q) (T : ℝ≥0)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμ : μ Set.univ < ⊤) :
    let a : (ℝ≥0 × Ω) → ℝ := fun p =>
      if p.1 ≤ T then Real.exp (-(q * (p.1 : ℝ))) else 0
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * H p
    let GW : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => a p.1 * HS p
    (letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable;
      let hML : MemLp GW (2 : ℝ≥0∞) (μ.prod (X.ν.restrict (Iio (0 : ℝ)))) :=
        avram_wave6_02_actual_discounted_ruin_stopped_Taylor_rightcont_product_MemLp
          X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv q hq T μ hμ;
      ∀ (NX : Ω → Measure (ℝ≥0 × ℝ))
        (hNX : ∀ ω, NX ω =
          ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧
            X.X t ω - Function.leftLim (fun s : ℝ≥0 => X.X s ω) t ≠ 0}).map
            (fun t : ℝ≥0 => (t, X.X t ω -
              Function.leftLim (fun s : ℝ≥0 => X.X s ω) t))))
        (B : ℕ → Set (((ℝ≥0 × Ω) × ℝ)))
        (hB : ∀ n, MeasurableSet (B n))
        (hBfinite : ∀ n, (μ.prod (X.ν.restrict (Iio (0 : ℝ)))) (B n) < ⊤)
        (hBmono : Monotone B) (hBcover : (⋃ n, B n) = Set.univ)
        (I : Lp ℝ (2 : ℝ≥0∞) (μ.prod (X.ν.restrict (Iio (0 : ℝ)))) →ₗ[ℝ] Lp ℝ (2 : ℝ≥0∞) P)
        (hIso : ∀ t, ‖I t‖ = ‖t‖)
        (hZero : ∀ t, ∫ ω, I t ω ∂P = 0)
        (clock : Measure ℝ≥0)
        (hSource : ∀ n,
          (I ((hML.indicator (hB n)).toLp ((B n).indicator GW)) : Ω → ℝ)
            =ᵐ[P] fun ω =>
            (∫ p, (B n).indicator GW ((p.1, ω), p.2) ∂(NX ω)) -
              ∫ t, ∫ z, (B n).indicator GW ((t, ω), z) ∂X.ν ∂clock),
      Tendsto (fun n =>
        I ((hML.indicator (hB n)).toLp ((B n).indicator GW)))
          Filter.atTop (nhds (I (hML.toLp GW))) ∧
      Tendsto (fun n =>
        ∫ ω, |((∫ p, (B n).indicator GW ((p.1, ω), p.2) ∂(NX ω)) -
          ∫ t, ∫ z, (B n).indicator GW ((t, ω), z) ∂X.ν ∂clock) -
            (I (hML.toLp GW) ω : ℝ)| ∂P)
        Filter.atTop (nhds 0) ∧
      Integrable (fun ω => (I (hML.toLp GW) ω : ℝ)) P ∧
      (∫ ω, I (hML.toLp GW) ω ∂P) = 0) := by sorry
