-- Prove2me | Theorems.hex_9d.hex_68.Thm_DeGiorgi_essSup_sub_const_add_ballMeasure
-- name    : DeGiorgi.essSup_sub_const_add_ballMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:58:30.114592+00:00
-- url     : https://prove2.me/theorems/9d68f774-18ea-5327-85e3-76b7165eb342
-- title:
--   De Giorgi: ess Sup sub const add ball Measure
-- statement:
--   The De Giorgi construction uses the ess Sup sub const add ball Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L393-L403
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L393-L403

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]

theorem DeGiorgi.essSup_sub_const_add_ballMeasure
    {u : E → ℝ} {c : E} {r m δ : ℝ}
    (hμ : ballMeasure c r ≠ 0)
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) u) :
    essSup (fun z => u z - m + δ) (ballMeasure c r) =
      essSup u (ballMeasure c r) - m + δ := by sorry
