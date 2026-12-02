-- Prove2me | Theorems.hex_6d.hex_d5.Thm_DeGiorgi_essInf_neg_of_bdd
-- name    : DeGiorgi.essInf_neg_of_bdd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:44:57.465016+00:00
-- url     : https://prove2.me/theorems/6dd584cd-e4e4-5878-9157-2b4f33e66e13
-- title:
--   De Giorgi: ess Inf neg of bdd
-- statement:
--   The De Giorgi construction uses the ess Inf neg of bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L169-L182
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L169-L182

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.essInf_neg_of_bdd
    {μ : Measure E} (hμ : μ ≠ 0) {u : E → ℝ}
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae μ) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae μ) u)
    (hneg_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae μ) (fun x => -u x))
    (hneg_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae μ) (fun x => -u x)) :
    essInf (fun x => -u x) μ = - essSup u μ := by sorry
