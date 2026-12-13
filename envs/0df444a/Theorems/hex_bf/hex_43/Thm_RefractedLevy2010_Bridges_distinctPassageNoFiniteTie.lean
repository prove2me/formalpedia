-- Prove2me | Theorems.hex_bf.hex_43.Thm_RefractedLevy2010_Bridges_distinctPassageNoFiniteTie
-- name    : RefractedLevy2010.Bridges.distinctPassageNoFiniteTie
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:16.467665+00:00
-- url     : https://prove2.me/theorems/bf435618-afed-5dec-9367-b1b8a1a78726
-- title:
--   Separated two-sided boundaries cannot have a finite passage tie
-- statement:
--   Right continuity at a finite strict entrance puts the path in the corresponding closed half-line. The two closed half-lines are disjoint.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.distinctPassageNoFiniteTie {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (a b : ℝ) (hb : b ≤ U 0 ω) (ha : U 0 ω ≤ a) (hba : b < a) :
    lower U b ω = upper U a ω → upper U a ω = ⊤  := by sorry
