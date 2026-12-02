-- Prove2me | Theorems.hex_64.hex_73.Thm_DeGiorgi_superExactInv_rhs_tendsto
-- name    : DeGiorgi.superExactInv_rhs_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:11:52.139473+00:00
-- url     : https://prove2.me/theorems/6473d0ad-48c0-5f21-b9bd-1905523cdc13
-- title:
--   De Giorgi: super Exact Inv rhs tendsto
-- statement:
--   The De Giorgi construction uses the super Exact Inv rhs tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L115-L126
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L115-L126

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

theorem DeGiorgi.superExactInv_rhs_tendsto
    {u : E → ℝ} {p : ℝ} {x : E}
    (hux : 0 < u x) :
    Filter.Tendsto (fun n : ℕ => superExactShiftPow (superEpsSeq n) (-p) (u x))
      Filter.atTop (nhds (|(u x)⁻¹| ^ p)) := by sorry
