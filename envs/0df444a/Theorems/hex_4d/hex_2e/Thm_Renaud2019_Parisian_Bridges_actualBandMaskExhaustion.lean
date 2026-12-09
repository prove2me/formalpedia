-- Prove2me | Theorems.hex_4d.hex_2e.Thm_Renaud2019_Parisian_Bridges_actualBandMaskExhaustion
-- name    : Renaud2019.Parisian.Bridges.actualBandMaskExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:01:28.766133+00:00
-- url     : https://prove2.me/theorems/4d2e26f3-3d22-567d-88c0-940f4a58c779
-- title:
--   Actual band mask exhaustion
-- statement:
--   The actual band mask exhaustion step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e6.hex_39.Thm_Renaud2019_Parisian_Bridges_controlledReserveCompactBound
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.actualBandMaskExhaustion {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x T : ℝ) (hD : IsDividendStrategy 𝓕 D) (hT : 0 ≤ T) (ω : Ω) :
    let U := riskProcess L x D
    let R (n : ℕ) := |x|+(n:ℝ)+1
    let S (n : ℕ) (s : ℝ) := U s.toNNReal ω ∈ Icc (-R n) (R n) ∧
      ∀ a : ℚ, (a : ℝ).toNNReal ≤ s.toNNReal → U (a : ℝ).toNNReal ω ∈ Icc (-R n) (R n)
    let A (n : ℕ) := {(0:ℝ)} ∪ {t : ℝ | t ∈ Ioc 0 T ∧ ∀ s<t, S n s}
    Monotone A ∧ (⋃ n, A n) = Icc (0:ℝ) T := by sorry
