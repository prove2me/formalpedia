-- Prove2me | Theorems.hex_b0.hex_91.Thm_DeGiorgi_moserRegTestPow_nonneg_of_nonneg
-- name    : DeGiorgi.moserRegTestPow_nonneg_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:16.300918+00:00
-- url     : https://prove2.me/theorems/b0910e0f-02d0-54de-adb9-13fb86644899
-- title:
--   De Giorgi: moser Reg Test Pow nonneg of nonneg
-- statement:
--   The `moserRegTestPow` is nonneg on nonneg inputs: since `smoothClip(t) ≥ 0` for `t ≥ 0`,
--   we have `(ε + smoothClip(t))^{p-1} ≥ ε^{p-1}`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean#L96-L114
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean#L96-L114

import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegTestPow_nonneg_of_nonneg
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht : 0 ≤ t) (hp : 1 < p) :
    0 ≤ moserRegTestPow ε N p t := by sorry
