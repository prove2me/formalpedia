-- Prove2me | Theorems.hex_7d.hex_cc.Thm_Mata2024_Bridges_stieltjesStepAtZero
-- name    : Mata2024.Bridges.stieltjesStepAtZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:28:26.55983+00:00
-- url     : https://prove2.me/theorems/7dcc7f45-2a0f-584a-b0fa-2dd2d6d3a194
-- title:
--   A cumulative step at the origin has one Dirac atom
-- statement:
--   A cumulative step at the origin has one Dirac atom. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.stieltjesStepAtZero (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ D : StieltjesFunction ℝ, (∀ t, D t = if t < 0 then 0 else δ) ∧
      D.measure = ENNReal.ofReal δ • Measure.dirac (0:ℝ) := by sorry
