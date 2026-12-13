-- Prove2me | Theorems.hex_b3.hex_ed.Thm_RefractedLevy2010_Bridges_killedDensityLimitFromIntervals
-- name    : RefractedLevy2010.Bridges.killedDensityLimitFromIntervals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:08.682519+00:00
-- url     : https://prove2.me/theorems/b3ed82cc-44c9-595e-80c6-989dc4c63b53
-- title:
--   Identify a killed density from convergent paths and clocks
-- statement:
--   Identify a killed density from convergent paths and clocks.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.killedDensityLimitFromIntervals {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hU : Regular U) (hUn : ∀ n,Regular (Un n)) (hUoc : UniformOnCompacts P Un U)
    (hAtom : ∀ a,NoOccupationAtom P U a)
    (T : Ω → ℝ≥0∞) (Tn : ℕ → Ω → ℝ≥0∞)
    (hT : Measurable T) (hTn : ∀ n,Measurable (Tn n))
    (hClock : ∀ᵐ ω ∂P,Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)))
    (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℝ) (fn : ℕ → ℝ → ℝ)
    (hn : ∀ n,HasDensity P (Un n) q (Tn n) (fn n))
    (hLim : ∀ y,Tendsto (fun n => fn n y) atTop (𝓝 (f y)))
    (hB : ∀ (l u : ℝ),∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop, ∀ y∈Icc l u,fn n y≤C) :
    HasDensity P U q T f  := by sorry
