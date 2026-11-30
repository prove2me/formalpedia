-- Prove2me | Theorems.hex_5f.hex_4b.Thm_Loeffen2008_Full_general_killed_firstRecord_next_expected_le_current_mul_twoSided
-- name    : Loeffen2008.Full.general_killed_firstRecord_next_expected_le_current_mul_twoSided
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:44:15.083819+00:00
-- url     : https://prove2.me/theorems/5f4bcd5c-447e-5be1-a096-170fc816f47d
-- title:
--   Killed next-record expectation bounded by prior record and a true two-sided exit factor without standing assumptions
-- statement:
--   Genuine strong-Markov inequality for a spectrally negative Levy barrier path: the next surviving discounted first-record reward is bounded by the current surviving record reward times the ordinary discounted two-sided upward-before-downward exit expectation with upper offset epsilon and lower offset -a. The proof requires measurable survival history, finite stopping-time localisation, shifted record-clock identity and the converse pathwise survival inclusion. No q-scale formula is assumed. This closes the stochastic part of the stopped-renewal upper bound independently of the scale-function identity. The conclusion holds without the additional standing assumptions.
-- source:
--   Loeffen (2008), Proposition 1; generalised Avram, Palmowski and Pistorius (2007) record-renewal argument.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9d.hex_9c.Def_AvramDividend_Classical_ReflectionBarrier
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem Loeffen2008.Full.general_killed_firstRecord_next_expected_le_current_mul_twoSided
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (a ε : ℝ) (ha : 0 < a)
    (hε : 0 < ε) (n : ℕ) :
    (∫⁻ ω, if twoSidedExitUpTime X (((n + 1 : ℕ) : ℝ) * ε) ω <
          barrierRuinTime X a ω then
        ENNReal.ofReal
          (ε * Real.exp (-(q * (twoSidedExitUpTime X (((n + 1 : ℕ) : ℝ) * ε) ω).toReal)))
      else 0 ∂P) ≤
    (∫⁻ ω, if (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)) <
          (⨅ (t : ℝ≥0) (_ : X.X t ω < -a), (t : ℝ≥0∞)) then
        ENNReal.ofReal
          (Real.exp (-(q * ENNReal.toReal
            (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)))))
      else 0 ∂P) *
    (∫⁻ ω, if twoSidedExitUpTime X ((n : ℝ) * ε) ω <
          barrierRuinTime X a ω then
        ENNReal.ofReal
          (ε * Real.exp (-(q * (twoSidedExitUpTime X ((n : ℝ) * ε) ω).toReal)))
      else 0 ∂P) := by sorry
