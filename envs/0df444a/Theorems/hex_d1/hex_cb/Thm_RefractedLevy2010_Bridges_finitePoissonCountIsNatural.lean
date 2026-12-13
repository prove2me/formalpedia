-- Prove2me | Theorems.hex_d1.hex_cb.Thm_RefractedLevy2010_Bridges_finitePoissonCountIsNatural
-- name    : RefractedLevy2010.Bridges.finitePoissonCountIsNatural
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:43:36.961206+00:00
-- url     : https://prove2.me/theorems/d1cb6387-0e47-5554-9ea7-389ee2385a1a
-- title:
--   A finite Poisson point-family count is a natural number
-- statement:
--   A finite Poisson point-family count is a natural number.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.finitePoissonCountIsNatural {Ω E : Type} [MeasurableSpace E]
    (K : ℕ → Ω → ℕ) (X : ℕ → ℕ → Ω → E) (ω : Ω) (A : Set E)
    (hA : MeasurableSet A) (hFin : poissonRandomMeasure K X ω A < ⊤) :
    ∃ n : ℕ, poissonRandomMeasure K X ω A = n  := by sorry
