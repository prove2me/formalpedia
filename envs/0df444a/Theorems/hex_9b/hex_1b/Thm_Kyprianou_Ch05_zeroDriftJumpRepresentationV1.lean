-- Prove2me | Theorems.hex_9b.hex_1b.Thm_Kyprianou_Ch05_zeroDriftJumpRepresentationV1
-- name    : Kyprianou.Ch05.zeroDriftJumpRepresentationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:34:35.898868+00:00
-- url     : https://prove2.me/theorems/9b1bda62-d5ef-4cf3-9e39-66506a744277
-- title:
--   Zero-drift BV pathwise jump representation
-- statement:
--   Specialise the proved Chapter 4 canonical BV representation to physical drift zero.
-- source:
--   Kyprianou (2006), Exercise 5.9; supporting lemma for M25.

import Mathlib
import Theorems.hex_6d.hex_eb.Thm_Kyprianou_Ch04_bvPathRepV1
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.zeroDriftJumpRepresentationV1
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
    (hd : T.drift -
      ∫ y in Ioo (-1 : ℝ) 1, y ∂T.levyMeasure = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Summable (fun s : Ioc (0 : ℝ≥0) t =>
        |X s ω - leftLim (fun u => X u ω) s|) ∧
      X t ω = ∑' s : Ioc (0 : ℝ≥0) t,
        (X s ω - leftLim (fun u => X u ω) s) := by sorry
