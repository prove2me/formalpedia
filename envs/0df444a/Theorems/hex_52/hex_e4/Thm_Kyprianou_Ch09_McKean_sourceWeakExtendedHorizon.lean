-- Prove2me | Theorems.hex_52.hex_e4.Thm_Kyprianou_Ch09_McKean_sourceWeakExtendedHorizon
-- name    : Kyprianou.Ch09.McKean.sourceWeakExtendedHorizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:25:40.225669+00:00
-- url     : https://prove2.me/theorems/52e49b3b-eb79-590c-83ad-8dd9010c85e8
-- title:
--   Weak passage at the actual extended horizon
-- statement:
--   Use the actual path infimum and right-continuous contact; deal explicitly with an infinite horizon.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

/-- Weak upper passage before a genuine exponential horizon is equivalent,
apart from finite ties, to the running maximum reaching the level.
The zero-discount horizon is kept at infinity rather than truncated. -/

theorem Kyprianou.Ch09.McKean.sourceWeakExtendedHorizon {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q a : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hDomain : Exercise91Domain P ν X q e) :
    let M := ν.map e
    let τ := firstWeakAbove X a
    ∀ᵐ p : Ω × WithTop ℝ≥0 ∂(P.prod M),
      (τ p.1 = ⊤ ∨ τ p.1 ≠ p.2) →
      (a ≤ pathSupAt X p.2 p.1 ↔ τ p.1 < p.2) := by sorry
