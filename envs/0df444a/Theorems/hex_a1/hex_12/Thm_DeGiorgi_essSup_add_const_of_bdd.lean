-- Prove2me | Theorems.hex_a1.hex_12.Thm_DeGiorgi_essSup_add_const_of_bdd
-- name    : DeGiorgi.essSup_add_const_of_bdd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:44:54.769977+00:00
-- url     : https://prove2.me/theorems/a112b4cd-d3d7-583e-8db4-64fafe9f1f4a
-- title:
--   De Giorgi: ess Sup add const of bdd
-- statement:
--   The De Giorgi construction uses the ess Sup add const of bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L129-L138
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L129-L138

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.essSup_add_const_of_bdd
    {μ : Measure E} (hμ : μ ≠ 0) {u : E → ℝ} (c : ℝ)
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae μ) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae μ) u) :
    essSup (fun x => u x + c) μ = essSup u μ + c := by sorry
