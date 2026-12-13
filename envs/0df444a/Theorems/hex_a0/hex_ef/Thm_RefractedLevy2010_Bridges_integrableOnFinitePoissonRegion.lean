-- Prove2me | Theorems.hex_a0.hex_ef.Thm_RefractedLevy2010_Bridges_integrableOnFinitePoissonRegion
-- name    : RefractedLevy2010.Bridges.integrableOnFinitePoissonRegion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:29:28.293115+00:00
-- url     : https://prove2.me/theorems/a0eff53b-4de0-5259-95ed-248bfe82807a
-- title:
--   Integrability of finite-valued marks on any finite actual Poisson region
-- statement:
--   Integrability of finite-valued marks on any finite actual Poisson region.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

theorem RefractedLevy2010.Bridges.integrableOnFinitePoissonRegion {Ω E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
    (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → E) (ω : Ω) (A : Set E)
    (hA : MeasurableSet A) (hFin : poissonRandomMeasure K J ω A < ⊤)
    (f : E → ℝ) (hf : Measurable f) :
    IntegrableOn f A (poissonRandomMeasure K J ω)  := by sorry
