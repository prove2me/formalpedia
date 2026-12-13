-- Prove2me | Theorems.hex_8c.hex_55.Thm_RefractedLevy2010_Bridges_levyProcessTransferPathLaw
-- name    : RefractedLevy2010.Bridges.levyProcessTransferPathLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:21:10.551845+00:00
-- url     : https://prove2.me/theorems/8c5589cc-9a1d-5984-9c03-31ff1fa634ac
-- title:
--   Full path law transfers the finite-dimensional Lévy process properties
-- statement:
--   Full path law transfers the finite-dimensional Lévy process properties.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.levyProcessTransferPathLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P)
    (hY0 : Y 0=fun _=>0)
    (hYc : ∀ᵐ ω ∂Q,IsCadlag (fun t => Y t ω))
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q) :
    IsLevyProcess Y Q  := by sorry
