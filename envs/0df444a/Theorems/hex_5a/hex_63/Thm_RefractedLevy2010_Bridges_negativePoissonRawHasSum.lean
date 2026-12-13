-- Prove2me | Theorems.hex_5a.hex_63.Thm_RefractedLevy2010_Bridges_negativePoissonRawHasSum
-- name    : RefractedLevy2010.Bridges.negativePoissonRawHasSum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:06.130195+00:00
-- url     : https://prove2.me/theorems/5a632ab5-23cb-5ed3-80a5-6bb37e05ce1a
-- title:
--   Sum negative Poisson windows over independent countable pieces
-- statement:
--   Sum negative Poisson windows over independent countable pieces.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.negativePoissonRawHasSum {Ω E : Type} [MeasurableSpace E] [Nonempty E]
    (K : ℕ → Ω → ℕ) (X : ℕ → ℕ → Ω → E) (ω : Ω)
    (μ : Measure E) [SigmaFinite μ] (f : E → ℝ)
    (hm : Measurable f) (hn : ∀ z, f z ≤ 0)
    (hI : Integrable f (poissonRandomMeasure K X ω)) :
    HasSum (fun k => pieceSum K X f k ω)
      (∫ z,f z ∂poissonRandomMeasure K X ω)  := by sorry
