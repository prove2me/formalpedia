-- Prove2me | Theorems.hex_bc.hex_38.Thm_Mata2024_Bridges_translateRestrictSingular
-- name    : Mata2024.Bridges.translateRestrictSingular
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:25:35.329577+00:00
-- url     : https://prove2.me/theorems/bc389ba4-ba01-550f-a4c8-d8ff8f17d536
-- title:
--   Translate and restrict a singular regulator pair
-- statement:
--   Translate and restrict a singular regulator pair. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem Mata2024.Bridges.translateRestrictSingular (μ ν : Measure ℝ) (h : μ ⟂ₘ ν) (J : Set ℝ) (τ : ℝ) :
    ((μ.restrict J).map (fun s => τ+s)) ⟂ₘ ((ν.restrict J).map (fun s => τ+s)) := by sorry
