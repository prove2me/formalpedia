-- Prove2me | Theorems.hex_4e.hex_9c.Thm_Loeffen2008_Full_general_barrierSupValue_le_closed_form_of_trueExit
-- name    : Loeffen2008.Full.general_barrierSupValue_le_closed_form_of_trueExit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:45:18.794917+00:00
-- url     : https://prove2.me/theorems/4e9c6eb7-7974-5475-be90-2b5ef5a24e3e
-- title:
--   Barrier value upper renewal bound from explicit strict exit factor without standing assumptions
-- statement:
--   For a spectrally negative Lévy process and strictly positive q,a,epsilon, assume the discounted strict epsilon-up-before-(-a)-down exit expectation is ENNReal.ofReal p, p≥0. Then the barrier strategy's discounted dividend value at the barrier is at most epsilon times the extended-real geometric reciprocal (1-p)^{-1}. This connects the already Proved pathwise domination of stopped dividend Stieltjes rewards by killed first-record sums, the Proved expectation Tonelli budget, and the Proved closed-form total expected first-record inequality. It does not invoke the still-Open corrected q-scale exit identity. The conclusion holds without the additional standing assumptions.
-- source:
--   Loeffen (2008), Proposition 1; generalised Avram, Palmowski and Pistorius (2007) record-renewal argument.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Theorems.hex_1f.hex_42.Thm_AvramDividend_Classical_barrierSup_stopped_indicator_reward_le_killed_record_tsum
import Theorems.hex_68.hex_99.Thm_AvramDividend_Classical_barrierSupValue_le_sum_expected_firstRecord_budgets
import Theorems.hex_cd.hex_7b.Thm_AvramDividend_Classical_killed_firstRecord_discount_reward_measurable
import Theorems.hex_f2.hex_19.Thm_AvramDividend_Classical_chat12_total_expected_upper_geometric_closed_form

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem Loeffen2008.Full.general_barrierSupValue_le_closed_form_of_trueExit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (p : ℝ) (hp : 0 ≤ p)
    (hExit : (∫⁻ ω, if
          (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)) <
          (⨅ (t : ℝ≥0) (_ : X.X t ω < -a), (t : ℝ≥0∞)) then
          ENNReal.ofReal (Real.exp
            (-(q * ENNReal.toReal
              (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)))))
      else 0 ∂P) = ENNReal.ofReal p) :
    barrierSupValue X a q ≤
      ENNReal.ofReal ε * (1 - ENNReal.ofReal p)⁻¹ := by sorry
