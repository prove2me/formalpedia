-- Prove2me | Theorems.hex_da.hex_c2.Thm_RefractedLevy2010_Bridges_levyLawFromMarginals
-- name    : RefractedLevy2010.Bridges.levyLawFromMarginals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:32:01.427448+00:00
-- url     : https://prove2.me/theorems/dac23fe1-fd19-578d-bb65-15fb2aa411e2
-- title:
--   The positive-time marginals of two genuine Lévy processes determine their full path laws
-- statement:
--   The positive-time marginals of two genuine Lévy processes determine their full path laws.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology BigOperators
noncomputable section

universe u v

theorem RefractedLevy2010.Bridges.levyLawFromMarginals {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hmX : ∀ t,Measurable (X t)) (hmY : ∀ t,Measurable (Y t))
    (hMarg : ∀ t,P.map (X t)=Q.map (Y t)) :
    IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q  := by sorry
