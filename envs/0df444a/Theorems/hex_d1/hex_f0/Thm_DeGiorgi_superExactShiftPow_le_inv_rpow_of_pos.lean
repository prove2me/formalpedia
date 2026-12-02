-- Prove2me | Theorems.hex_d1.hex_f0.Thm_DeGiorgi_superExactShiftPow_le_inv_rpow_of_pos
-- name    : DeGiorgi.superExactShiftPow_le_inv_rpow_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:12:02.662372+00:00
-- url     : https://prove2.me/theorems/d1f02328-7f3d-560b-9f0e-e423750ed68b
-- title:
--   De Giorgi: super Exact Shift Pow le inv rpow of pos
-- statement:
--   The De Giorgi construction uses the super Exact Shift Pow le inv rpow of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L128-L138
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L128-L138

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

theorem DeGiorgi.superExactShiftPow_le_inv_rpow_of_pos
    {ε q t : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) (ht : 0 < t) :
    superExactShiftPow ε (-q) t ≤ |t⁻¹| ^ q := by sorry
