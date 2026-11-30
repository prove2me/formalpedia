-- Prove2me | Theorems.hex_7c.hex_ca.Thm_sq_diff_condExpExceptCoord_bound
-- name    : sq_diff_condExpExceptCoord_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:28.608826+00:00
-- url     : https://prove2.me/theorems/7cca0ebc-4057-5687-b543-d0e62484c3dd
-- title:
--   sq diff cond Exp Except Coord bound: sq diff cond Exp Except Coord bound
-- statement:
--   Bound on composed conditional expectation deviations:
--       E[(E^{(0)}f - E^{(j)}(E^{(0)}f))²] ≤ E[(f - E^{(j)}f)²] for j ≠ 0.
--       This uses commutativity, linearity, and Jensen.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L1076-L1132
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L1076-L1132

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

theorem sq_diff_condExpExceptCoord_bound [NeZero n] {j : Fin n} (h0j : (0 : Fin n) ≠ j)
    (f : (Fin n → Ω) → ℝ) (hf : MemLp f 2 μˢ) :
    ∫ x, (condExpExceptCoord (μs := μs) (0 : Fin n) f x -
          condExpExceptCoord (μs := μs) j (condExpExceptCoord (μs := μs) (0 : Fin n) f) x)^2 ∂μˢ ≤
    ∫ x, (f x - condExpExceptCoord (μs := μs) j f x)^2 ∂μˢ := by sorry
