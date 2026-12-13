-- Prove2me | Theorems.hex_85.hex_61.Thm_RefractedLevy2010_Bridges_strictLowerLanding
-- name    : RefractedLevy2010.Bridges.strictLowerLanding
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:45:18.664549+00:00
-- url     : https://prove2.me/theorems/8561f148-48d8-5dae-bada-aa9ccc121409
-- title:
--   Any strict negative ruin landing has nonnegative prestate
-- statement:
--   Use right continuity and actual left limits, and the definition of the first strictly negative clock.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.strictLowerLanding {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hL : ∀ t > 0, ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))
    (t : ℝ≥0) (ht : 0 < t) (hStop : (t : ℝ≥0∞) ≤ lower U 0 ω) (hNeg : U t ω < 0) :
    lower U 0 ω = (t : ℝ≥0∞) ∧ 0 ≤ leftValue U t ω ∧ U t ω-leftValue U t ω < 0  := by sorry
