-- Prove2me | Theorems.hex_73.hex_65.Thm_Renaud2019_Parisian_Bridges_expectedParisianContinuation
-- name    : Renaud2019.Parisian.Bridges.expectedParisianContinuation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:15:17.571957+00:00
-- url     : https://prove2.me/theorems/7365c4dd-87c8-58f1-8df9-5449a1c632e8
-- title:
--   Conditional Parisian continuation at deterministic time
-- statement:
--   Adapt the active-event and current-reserve history, then restart the measurable occupation-discounted future path independently.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_44.hex_21.Thm_Renaud2019_Parisian_Bridges_measurableKilledPathPayoff
import Theorems.hex_3b.hex_96.Thm_Renaud2019_Parisian_Bridges_deterministicPathPayoffRestart
import Theorems.hex_72.hex_da.Thm_AvramDividend_Classical_upperPassage_stopping_rightCont_filtration

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.expectedParisianContinuation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q a : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ (F : ℝ → ℝ≥0∞) (G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞), Measurable F ∧ Measurable G ∧
      (∀ y ≤ a, F y = killedUpValue L p q y a) ∧ (∀ y, F y ≤ 1) ∧
      (∀ (y : ℝ) (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
        let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : a < y+f t), (t : ℝ≥0∞)
        G (y,f) = if T = ⊤ then 0 else
          ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
            {s : ℝ | 0 < s ∧ s ≤ T.toReal ∧ y+f s.toNNReal < 0}).toReal))) ∧
      ∀ x ≤ a, ∀ s : ℝ≥0,
        let T := firstUp L x a
        let Y (w : Ω) := x+L.X s w
        (∫⁻ w, if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w then
          G (Y w,fun u => L.X (s+u) w - L.X s w) else 0 ∂P) =
            ∫⁻ w, if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w then F (Y w) else 0 ∂P := by sorry
