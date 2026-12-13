-- Prove2me | Theorems.hex_a9.hex_cc.Thm_RefractedLevy2010_Bridges_mittagLefflerLaplaceTerms
-- name    : RefractedLevy2010.Bridges.mittagLefflerLaplaceTerms
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:02:14.101946+00:00
-- url     : https://prove2.me/theorems/a9cc6d6f-dcb6-5a23-943b-99de494a9824
-- title:
--   Exact Laplace integrals of signed Mittag-Leffler terms
-- statement:
--   Compute each term and its absolute integral by the Gamma change of scale.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Real
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.mittagLefflerLaplaceTerms (β c θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) (n : ℕ) :
    let f (t : ℝ) := exp (-θ*t)*((-c*t^β)^n / Gamma (β*(n:ℝ)+1))
    IntegrableOn f (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), f t) = θ⁻¹*((-c)/θ^β)^n ∧
    (∫ t in Ioi (0 : ℝ), ‖f t‖) = θ⁻¹*(|c|/θ^β)^n  := by sorry
