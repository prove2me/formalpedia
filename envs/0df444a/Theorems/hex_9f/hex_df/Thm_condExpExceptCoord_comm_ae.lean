-- Prove2me | Theorems.hex_9f.hex_df.Thm_condExpExceptCoord_comm_ae
-- name    : condExpExceptCoord_comm_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:24.821946+00:00
-- url     : https://prove2.me/theorems/9fdfbd25-c384-5b75-a8a0-cb2bbc244ec1
-- title:
--   cond Exp Except Coord comm ae: cond Exp Except Coord comm ae
-- statement:
--   A.e. commutativity of conditional expectations: E^{(i)}(E^{(j)}f) = E^{(j)}(E^{(i)}f) a.e. for i ≠ j.
--       This follows from Fubini since the conditional expectations integrate over independent coordinates.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L698-L829
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L698-L829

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

theorem condExpExceptCoord_comm_ae {i j : Fin n} (hij : i ≠ j) (f : (Fin n → Ω) → ℝ)
    (hf : Integrable f μˢ) :
    condExpExceptCoord (μs := μs) i (condExpExceptCoord (μs := μs) j f) =ᶠ[ae μˢ]
    condExpExceptCoord (μs := μs) j (condExpExceptCoord (μs := μs) i f) := by sorry
