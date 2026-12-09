-- Prove2me | Theorems.hex_cb.hex_45.Thm_Renaud2019_Parisian_Bridges_actualSlidingCashPathLimit
-- name    : Renaud2019.Parisian.Bridges.actualSlidingCashPathLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:00:15.352515+00:00
-- url     : https://prove2.me/theorems/cb4548fa-a6a0-5f1c-b63e-50e52941ee4c
-- title:
--   Pathwise convergence of actual sliding cash
-- statement:
--   Use the real-time projection of payments and the chronological Stieltjes gradient calculation over the stopped band.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_b6.hex_1a.Thm_Renaud2019_Parisian_Bridges_realProjectedPaymentPaths
import Theorems.hex_af.hex_f5.Thm_Renaud2019_Parisian_Bridges_dividendIcoMassDifference
import Theorems.hex_52.hex_e8.Thm_Renaud2019_Parisian_Bridges_dividendFixedHorizonMeasure
import Theorems.hex_3b.hex_f7.Thm_Renaud2019_Parisian_Bridges_slidingCashDifferenceLimit
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.actualSlidingCashPathLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hmax : ∀ n, h n ≤ 1) (hlim : Tendsto h atTop (𝓝 0))
    (d B f : ℝ → ℝ) (hd : Continuous d) (hB : Continuous B)
    (hf : ∀ z, HasDerivAt f (d z) z)
    (M : ℝ) (hM : 0 ≤ M) (hdb : ∀ y, ‖d y‖ ≤ M) (hBb : ∀ y, ‖B y‖ ≤ 1)
    (x T : ℝ) (hT : 0 < T)
    (S : Set ℝ) (hS : ∀ a b : ℝ, a ≤ b → b ∈ S → a ∈ S) (hmS : MeasurableSet S)
    (hSL : MeasurableSet {t : ℝ | ∀ s<t, s ∈ S}) :
    let X (s : ℝ) := L.X s.toNNReal ω
    let l (s : ℝ) := D s.toNNReal ω
    let r (s : ℝ) := rightLimit D s.toNNReal ω
    Tendsto (fun n => (∫ s in Ioo (0:ℝ) T,
        if s ∈ S then B s*(f (x+X (s+h n)-l s)-f (x+X (s+h n)-l (s+h n))) else 0)/(h n))
      atTop (𝓝 (∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, s ∈ S) then
         B t*(∫ u in Ioo (0:ℝ) 1, d (x+X t-((1-u)*l t+u*r t))) else 0)
          ∂(dividendMeasure D ω).restrict (Icc 0 (T+1)))) := by sorry
