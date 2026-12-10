-- Prove2me | Theorems.hex_99.hex_0d.Thm_Mata2024_Bridges_discountedOccupationTranslate
-- name    : Mata2024.Bridges.discountedOccupationTranslate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:43:20.236513+00:00
-- url     : https://prove2.me/theorems/990da4df-fbbc-5316-8e4e-facc87c5b055
-- title:
--   discountedOccupationTranslate
-- statement:
--   Translate a finite-start discounted occupation integral to elapsed time.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.discountedOccupationTranslate (α : ℝ) (s : ℝ≥0) (D : WithTop ℝ≥0) (f g : ℝ≥0 → ℝ)
    (h : ∀ u : ℝ≥0, (u:WithTop ℝ≥0)<D → f (s+u)=g u) :
    (∫ t in Ici (0:ℝ),
        if (s:WithTop ℝ≥0)≤(t.toNNReal:WithTop ℝ≥0) ∧
          (t.toNNReal:WithTop ℝ≥0)<(s:WithTop ℝ≥0)+D
        then Real.exp (-α*t)*f t.toNNReal else 0) =
      Real.exp (-α*(s:ℝ)) * (∫ u in Ici (0:ℝ),
        if (u.toNNReal:WithTop ℝ≥0)<D then Real.exp (-α*u)*g u.toNNReal else 0) := by sorry
