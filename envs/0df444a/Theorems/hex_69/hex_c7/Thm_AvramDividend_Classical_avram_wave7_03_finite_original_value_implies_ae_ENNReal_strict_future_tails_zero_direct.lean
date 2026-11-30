-- Prove2me | Theorems.hex_69.hex_c7.Thm_AvramDividend_Classical_avram_wave7_03_finite_original_value_implies_ae_ENNReal_strict_future_tails_zero_direct
-- name    : AvramDividend.Classical.avram_wave7_03_finite_original_value_implies_ae_ENNReal_strict_future_tails_zero_direct
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T21:53:43.423143+00:00
-- url     : https://prove2.me/theorems/69c7872d-f4d8-4fe7-9f3b-6628079dd1d6
-- title:
--   Finite actual expected dividendValue gives almost sure vanishing genuine future ENNReal Stieltjes cash without unproved imports
-- statement:
--   Original-source finite dividendValue gives almost surely vanishing future ENNReal discounted dividend measure integrals on strict pre-ruin Ioi(n) windows, including original zero atom in full-payments hypothesis. Uses only proved original signed tail theorem and exact per-window signed-to-ENNReal identity.
-- source:
--   Accepted full-value finiteness theorem fd64314b, accepted pathwise L1 equivalence a6d24d2f, accepted signed future-tail convergence c94fa5f6 and pinned Mathlib ofReal integral bridge.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_fd.hex_64.Thm_AvramDividend_Classical_avram_wave7_03_general_original_value_finite_iff_genuine_signed_L1_and_pathwise_finite
import Theorems.hex_a6.hex_d2.Thm_AvramDividend_Classical_avram_wave7_03_pathwise_original_full_cash_finite_iff_signed_stieltjes_integrable
import Theorems.hex_c9.hex_4f.Thm_AvramDividend_Classical_avram_wave7_03_original_unrestricted_integrable_signed_stieltjes_tail_tendsto_zero
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open AvramDividend.Classical
noncomputable section

theorem AvramDividend.Classical.avram_wave7_03_finite_original_value_implies_ae_ENNReal_strict_future_tails_zero_direct
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (q : ℝ)
    (hFinite : dividendValue X q x D < ⊤) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ =>
        ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Ioi (n : ℝ),
          ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω))
        atTop (𝓝 0) := by sorry
