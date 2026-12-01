-- Prove2me | Theorems.hex_65.hex_fb.Thm_Loeffen2008_Full_finite_exponential_mixture_completely_monotone
-- name    : Loeffen2008.Full.finite_exponential_mixture_completely_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:07:27.990223+00:00
-- url     : https://prove2.me/theorems/65fb79b4-83cf-5bfd-bf7c-5fa12c796096
-- title:
--   Finite exponential mixture is completely monotone
-- statement:
--   For positive mixture weights and rates summing to one, the finite exponential mixture density is smooth and completely monotone on the positive half-line.
-- source:
--   Loeffen (2008), Section 5; density family statement.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.finite_exponential_mixture_completely_monotone
    (m : ℕ) (A β : Fin m → ℝ) (hpos : ∀ j, 0 < A j ∧ 0 < β j)
    (hsum : (∑ j, A j) = 1) :
    ContDiffOn ℝ ⊤
      (fun x : ℝ => ∑ j, A j * β j * Real.exp (-β j*x)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n
        (fun x : ℝ => ∑ j, A j * β j * Real.exp (-β j*x)) (Ioi 0) x := by sorry
