-- Prove2me | Theorems.hex_69.hex_ed.Thm_Kyprianou_Ch05_levyBVInfiniteActivityAtomlessV1
-- name    : Kyprianou.Ch05.levyBVInfiniteActivityAtomlessV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:57:53.640187+00:00
-- url     : https://prove2.me/theorems/69edf7c7-bf77-4857-8f39-38a71f3033f7
-- title:
--   Fixed-time atomlessness of infinite-activity BV Lévy laws
-- statement:
--   Generalise Chapter 5 fixed-time atomlessness via the real part of the Lévy exponent and Wiener averaging; split finite annuli and exploit the positive or negative infinite-mass half-line.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorems 3 and 8; independent reduction of original obligations.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.levyBVInfiniteActivityAtomlessV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P)
    (T : LevyKhintchineTriple)
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp (((t : ℝ) : ℂ) *
          Kyprianou.Ch01.levyTripleExponent T ξ))
    (hBV : T.gaussianVariance = 0 ∧
      (∫⁻ y in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal |y| ∂T.levyMeasure) < ⊤)
    (hInfinite : T.levyMeasure univ = ⊤) :
    ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, P {ω | X t ω = x} = 0 := by sorry
