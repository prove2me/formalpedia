-- Prove2me | Theorems.hex_79.hex_94.Thm_RefractedLevy2010_Bridges_nonAtomicOccupationLimit
-- name    : RefractedLevy2010.Bridges.nonAtomicOccupationLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:33:53.251052+00:00
-- url     : https://prove2.me/theorems/799461b3-8042-5227-84ea-d062c481f6bf
-- title:
--   Atom-free strong limit from density convergence on intervals
-- statement:
--   Fatou bounds fixed-level occupation by the limiting density mass of every interval around the level. The unit-discount occupation bound gives finite mass on an initial interval; continuity from above excludes an atom.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.nonAtomicOccupationLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n, Regular (Un n))
    (hlim : UniformOnCompacts P Un U)
    (g : ℝ → ℝ≥0∞) (hg : AEMeasurable g volume)
    (hconv : ∀ l u : ℝ, l ≤ u →
      Tendsto (fun n => occupation P (Un n) 1 (fun _ => ⊤) (Icc l u))
        atTop (𝓝 (∫⁻ y in Icc l u, g y))) :
    ∀ a, NoOccupationAtom P U a  := by sorry
