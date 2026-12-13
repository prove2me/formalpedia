-- Prove2me | Theorems.hex_99.hex_d7.Thm_RefractedLevy2010_Bridges_intervalOccupationLimit
-- name    : RefractedLevy2010.Bridges.intervalOccupationLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:46:28.71123+00:00
-- url     : https://prove2.me/theorems/99d7feda-48a1-5867-a416-4a0a5e2333d4
-- title:
--   Strong convergence implies occupation convergence on atom-free intervals
-- statement:
--   At almost every time and path, endpoint inequalities eventually coincide for all approximants. Discounted dominated convergence gives the interval mass convergence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.intervalOccupationLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n, Regular (Un n))
    (hlim : UniformOnCompacts P Un U) (q l u : ℝ) (hq : 0 < q)
    (hl : NoOccupationAtom P U l) (hu : NoOccupationAtom P U u) :
    Tendsto (fun n => occupation P (Un n) q (fun _ => ⊤) (Icc l u)) atTop
      (𝓝 (occupation P U q (fun _ => ⊤) (Icc l u)))  := by sorry
