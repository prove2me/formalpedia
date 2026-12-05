-- Prove2me | Theorems.hex_a3.hex_68.Thm_Kyprianou_Ch08_StageB_withDensityCancelAddedNonnegativeRealDensityV1
-- name    : Kyprianou.Ch08.StageB.withDensityCancelAddedNonnegativeRealDensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:14:04.201608+00:00
-- url     : https://prove2.me/theorems/a36805bf-4d18-5710-b479-af14aaf7025b
-- title:
--   Cancel an added nonnegative density from a measure identity
-- statement:
--   Let a finite positive measure plus a measure of nonnegative real density G equal a measure with density given by the positive part of F. Then the first measure has density given by the positive part of F−G.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.withDensityCancelAddedNonnegativeRealDensityV1 {E : Type*} [MeasurableSpace E] (μ U : Measure E)
    [SigmaFinite μ] [IsFiniteMeasure U]
    (F G : E → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hG0 : ∀ᵐ z ∂μ, 0 ≤ G z)
    (h : U + μ.withDensity (fun z => ENNReal.ofReal (G z)) =
      μ.withDensity (fun z => ENNReal.ofReal (F z))) :
    U = μ.withDensity (fun z => ENNReal.ofReal (F z - G z)) := by sorry
