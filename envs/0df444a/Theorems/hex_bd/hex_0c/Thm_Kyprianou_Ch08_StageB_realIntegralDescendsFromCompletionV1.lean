-- Prove2me | Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
-- name    : Kyprianou.Ch08.StageB.realIntegralDescendsFromCompletionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:39:02.324815+00:00
-- url     : https://prove2.me/theorems/bd0c7c65-7f2c-5af1-a85a-dc44e7d5504e
-- title:
--   Real integrals agree before and after measure completion
-- statement:
--   A real function integrable under the completion is integrable under the original measure and has the same integral.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.realIntegralDescendsFromCompletionV1 {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (hf : Integrable f P.completion) :
    Integrable f P ∧ (∫ ω, f ω ∂P.completion) = (∫ ω, f ω ∂P) := by sorry
