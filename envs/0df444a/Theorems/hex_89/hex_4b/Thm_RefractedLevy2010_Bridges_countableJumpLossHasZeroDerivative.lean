-- Prove2me | Theorems.hex_89.hex_4b.Thm_RefractedLevy2010_Bridges_countableJumpLossHasZeroDerivative
-- name    : RefractedLevy2010.Bridges.countableJumpLossHasZeroDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:59:30.68634+00:00
-- url     : https://prove2.me/theorems/894b9cb3-15c0-51e5-817d-32ff5b919e3d
-- title:
--   A countably supported Stieltjes jump loss has zero derivative almost everywhere
-- statement:
--   The Stieltjes measure is singular to Lebesgue measure, so its Radon–Nikodym derivative vanishes and the path derivative equals the linear drift.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter

theorem RefractedLevy2010.Bridges.countableJumpLossHasZeroDerivative (J : StieltjesFunction ℝ) (S : Set ℝ)
    (hS : S.Countable) (hsupp : J.measure Sᶜ = 0) (d x : ℝ) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt (fun t => x+d*t-J t) d t  := by sorry
