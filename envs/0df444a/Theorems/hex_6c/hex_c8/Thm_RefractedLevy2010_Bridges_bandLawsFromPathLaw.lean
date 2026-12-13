-- Prove2me | Theorems.hex_6c.hex_c8.Thm_RefractedLevy2010_Bridges_bandLawsFromPathLaw
-- name    : RefractedLevy2010.Bridges.bandLawsFromPathLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:10:19.064198+00:00
-- url     : https://prove2.me/theorems/6cc847da-e18d-5b47-9593-288bb6b19c73
-- title:
--   Both band payoffs are determined by the refracted path law
-- statement:
--   Evaluate the exact measurable strict exit and occupation functionals on paths having the common law.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.bandLawsFromPathLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (U : ℝ≥0 → Ω → ℝ) (V : ℝ≥0 → Ω' → ℝ)
    (hU : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hV : ∀ ω t, ContinuousWithinAt (fun s => V s ω) (Ici t) t)
    (hEq : IdentDistrib (fun ω t => U t ω) (fun ω t => V t ω) P Q)
    (q a l : ℝ) (hq : 0 ≤ q) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U l ω} =
      exitValue Q q (upper V a) {ω | upper V a ω < lower V l ω} ∧
    (0 < q → ∀ B : Set ℝ, MeasurableSet B →
      occupation P U q (fun ω => min (lower U l ω) (upper U a ω)) B =
        occupation Q V q (fun ω => min (lower V l ω) (upper V a ω)) B)  := by sorry
