-- Prove2me | Theorems.hex_5d.hex_9b.Thm_Noba2021_Bridges_exponentialMarkProductFromTails
-- name    : Noba2021.Bridges.exponentialMarkProductFromTails
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:56.594066+00:00
-- url     : https://prove2.me/theorems/5d9bc43d-06ba-5e61-b12c-fcdee457acf4
-- title:
--   Exponential waiting time and independent mark from mixed tails
-- statement:
--   Determine the full joint measure of a positive waiting time and mark from its mixed tail probabilities.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.exponentialMarkProductFromTails {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) (hr : 0<r)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (T J : Ω → ℝ) (hT : AEMeasurable T P) (hJ : AEMeasurable J P)
    (hPos : ∀ᵐ ω ∂P, 0<T ω)
    (hTail : ∀ t≥(0:ℝ), ∀ B : Set ℝ, MeasurableSet B →
      P {ω | t<T ω ∧ J ω∈B}=ENNReal.ofReal (Real.exp (-r*t))*F B) :
    P.map (fun ω => (T ω,J ω))=(expMeasure r).prod F := by sorry
