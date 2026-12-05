-- Prove2me | Theorems.hex_8c.hex_a3.Thm_Kyprianou_Ch08_StageB_independentCountableClocksAvoidFixedTimeNullEventsV1
-- name    : Kyprianou.Ch08.StageB.independentCountableClocksAvoidFixedTimeNullEventsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:19:22.557211+00:00
-- url     : https://prove2.me/theorems/8ca313f6-7a95-5537-8368-c71075195bed
-- title:
--   Independent countable random clocks avoid fixed-time null events
-- statement:
--   If a jointly measurable mark vanishes almost surely at each fixed time, every independent clock in a countable family also sees zero mark.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.independentCountableClocksAvoidFixedTimeNullEventsV1 {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [SFinite P] [SFinite Q]
    (T : ℕ → Ω → ℝ≥0) (hT : ∀ n, Measurable (T n))
    (J : ℝ≥0 × Ω' → ℝ) (hJ : Measurable J)
    (h0 : ∀ t : ℝ≥0, ∀ᵐ w ∂Q, J (t,w) = 0) :
    ∀ᵐ p ∂(P.prod Q), ∀ n : ℕ, J (T n p.1,p.2) = 0 := by sorry
