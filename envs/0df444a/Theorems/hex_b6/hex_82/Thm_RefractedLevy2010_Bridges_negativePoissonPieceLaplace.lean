-- Prove2me | Theorems.hex_b6.hex_82.Thm_RefractedLevy2010_Bridges_negativePoissonPieceLaplace
-- name    : RefractedLevy2010.Bridges.negativePoissonPieceLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:29:28.483064+00:00
-- url     : https://prove2.me/theorems/b682d607-e36b-59f2-9a6e-f72cd74686cc
-- title:
--   Exact negative Laplace transform of one independent Poisson piece
-- statement:
--   Exact negative Laplace transform of one independent Poisson piece.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.negativePoissonPieceLaplace {Ω E : Type} [MeasurableSpace E] [MeasurableSpace Ω] [Nonempty E]
    {K : ℕ → Ω → ℕ} {J : ℕ → ℕ → Ω → E}
    {m : Measure E} [SigmaFinite m] {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : IsPoissonPointFamily K J m P)
    (f : E → ℝ) (hf : Measurable f) (hneg : ∀ x,f x≤0) (k : ℕ) :
    (∫ ω,Real.exp (pieceSum K J f k ω) ∂P) =
      Real.exp (∫ x in prmPiece m k, (Real.exp (f x)-1) ∂m)  := by sorry
