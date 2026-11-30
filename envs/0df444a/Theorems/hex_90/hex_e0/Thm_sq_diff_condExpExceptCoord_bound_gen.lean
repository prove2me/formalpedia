-- Prove2me | Theorems.hex_90.hex_e0.Thm_sq_diff_condExpExceptCoord_bound_gen
-- name    : sq_diff_condExpExceptCoord_bound_gen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:29.368459+00:00
-- url     : https://prove2.me/theorems/90e02418-ad91-5a73-82a4-46242d17f064
-- title:
--   sq diff cond Exp Except Coord bound gen: sq diff cond Exp Except Coord bound gen
-- statement:
--   Generalized contraction: E[(E^{(i)}f - E^{(j)}(E^{(i)}f))²] ≤ E[(f - E^{(j)}f)²] for any i ≠ j.
--       This extends sq_diff_condExpExceptCoord_bound to arbitrary pairs of coordinates.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L1136-L1189
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L1136-L1189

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

theorem sq_diff_condExpExceptCoord_bound_gen [NeZero n] {i j : Fin n} (hij : i ≠ j)
    (f : (Fin n → Ω) → ℝ) (hf : MemLp f 2 μˢ) :
    ∫ x, (condExpExceptCoord (μs := μs) i f x -
          condExpExceptCoord (μs := μs) j (condExpExceptCoord (μs := μs) i f) x)^2 ∂μˢ ≤
    ∫ x, (f x - condExpExceptCoord (μs := μs) j f x)^2 ∂μˢ := by sorry
