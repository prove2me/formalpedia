-- Prove2me | Theorems.hex_86.hex_ef.Thm_RefractedLevy2010_Bridges_rationalSupJointMeasurable
-- name    : RefractedLevy2010.Bridges.rationalSupJointMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:44:03.042487+00:00
-- url     : https://prove2.me/theorems/86effbf1-0ef6-5aaf-a3aa-2544d413ffdc
-- title:
--   Joint measurability of the rational envelope
-- statement:
--   Take a countable supremum over rational starting states of measurable sections.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.rationalSupJointMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (V : ℚ → Ω → ℝ) (hV : ∀ q, Measurable (V q))
    (F : Ω → ℝ) (hF : Measurable F)
    (c : Ω → ℝ) (hc : Measurable c) (hBounds : ∀ ω q, q + F ω-c ω ≤ V q ω ∧ V q ω ≤ q+F ω) :
    Measurable (fun p : ℝ × Ω => sSup {z : ℝ | ∃ q : ℚ, (q : ℝ) < p.1 ∧ V q p.2 = z})  := by sorry
