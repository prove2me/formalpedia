-- Prove2me | Theorems.hex_65.hex_0c.Thm_DeGiorgi_superExactFwd_rhs_tendsto
-- name    : DeGiorgi.superExactFwd_rhs_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:12:36.031149+00:00
-- url     : https://prove2.me/theorems/650cb0b0-2912-57b4-8ff0-fa2231812587
-- title:
--   De Giorgi: super Exact Fwd rhs tendsto
-- statement:
--   The De Giorgi construction uses the super Exact Fwd rhs tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L247-L256
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L247-L256

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
omit [NeZero d]

theorem DeGiorgi.superExactFwd_rhs_tendsto
    {u : E → ℝ} {p : ℝ} {x : E}
    (hux : 0 < u x) :
    Filter.Tendsto (fun n : ℕ => superExactShiftPow (superEpsSeq n) p (u x))
      Filter.atTop (nhds (|u x| ^ p)) := by sorry
