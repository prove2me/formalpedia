-- Prove2me | Theorems.hex_c6.hex_57.Thm_DeGiorgi_essSup_neg_of_bdd
-- name    : DeGiorgi.essSup_neg_of_bdd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:44:54.653262+00:00
-- url     : https://prove2.me/theorems/c657c0bb-3256-59ce-bebc-ed1a7e407e09
-- title:
--   De Giorgi: ess Sup neg of bdd
-- statement:
--   The De Giorgi construction uses the ess Sup neg of bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L153-L166
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L153-L166

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.essSup_neg_of_bdd
    {μ : Measure E} (hμ : μ ≠ 0) {u : E → ℝ}
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae μ) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae μ) u)
    (hneg_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae μ) (fun x => -u x))
    (hneg_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae μ) (fun x => -u x)) :
    essSup (fun x => -u x) μ = - essInf u μ := by sorry
