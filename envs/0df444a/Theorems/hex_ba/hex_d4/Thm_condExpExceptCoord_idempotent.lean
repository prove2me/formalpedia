-- Prove2me | Theorems.hex_ba.hex_d4.Thm_condExpExceptCoord_idempotent
-- name    : condExpExceptCoord_idempotent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:29.844999+00:00
-- url     : https://prove2.me/theorems/bad4407a-43f1-58ae-842c-f05add048e30
-- title:
--   cond Exp Except Coord idempotent: cond Exp Except Coord idempotent
-- statement:
--   Idempotence of conditional expectation: E^{(i)}(E^{(i)}f) = E^{(i)}f.
--       Since E^{(i)}f doesn't depend on coordinate i, integrating over i again gives the same result.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L1193-L1207
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L1193-L1207

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs

theorem condExpExceptCoord_idempotent (i : Fin n) (f : (Fin n → Ω) → ℝ) :
    condExpExceptCoord (μs := μs) i (condExpExceptCoord (μs := μs) i f) =
    condExpExceptCoord (μs := μs) i f := by sorry
