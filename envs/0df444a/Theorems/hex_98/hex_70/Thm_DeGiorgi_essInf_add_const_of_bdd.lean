-- Prove2me | Theorems.hex_98.hex_70.Thm_DeGiorgi_essInf_add_const_of_bdd
-- name    : DeGiorgi.essInf_add_const_of_bdd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:44:58.611544+00:00
-- url     : https://prove2.me/theorems/987079c5-de35-5a78-81d8-51a4fafcb916
-- title:
--   De Giorgi: ess Inf add const of bdd
-- statement:
--   The De Giorgi construction uses the ess Inf add const of bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L141-L150
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L141-L150

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.essInf_add_const_of_bdd
    {μ : Measure E} (hμ : μ ≠ 0) {u : E → ℝ} (c : ℝ)
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae μ) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae μ) u) :
    essInf (fun x => u x + c) μ = essInf u μ + c := by sorry
