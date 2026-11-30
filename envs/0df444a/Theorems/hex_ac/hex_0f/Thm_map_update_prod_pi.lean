-- Prove2me | Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
-- name    : map_update_prod_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:53:48.954368+00:00
-- url     : https://prove2.me/theorems/ac0f0df8-874c-550c-9b0a-e327001d44be
-- title:
--   map update prod pi: map update prod pi
-- statement:
--   The map update prod pi construction uses the map update prod pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L88-L133
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L88-L133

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
variable (i : Fin n) (f : (Fin n → Ω) → ℝ)

theorem map_update_prod_pi :
    Measure.map (fun p : Ω × (Fin n → Ω) => Function.update p.2 i p.1) ((μs i).prod μˢ) = μˢ := by sorry
