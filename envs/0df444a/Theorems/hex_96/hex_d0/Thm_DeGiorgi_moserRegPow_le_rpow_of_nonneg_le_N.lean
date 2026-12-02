-- Prove2me | Theorems.hex_96.hex_d0.Thm_DeGiorgi_moserRegPow_le_rpow_of_nonneg_le_N
-- name    : DeGiorgi.moserRegPow_le_rpow_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:47:13.651091+00:00
-- url     : https://prove2.me/theorems/96d01e00-025e-5e8f-b676-08840a8ef071
-- title:
--   De Giorgi: moser Reg Pow le rpow of nonneg le N
-- statement:
--   `moserRegPow ε N p t ≤ (ε + t) ^ (p / 2)` for `0 ≤ t ≤ N`, since
--   `moserRegPow t = (ε + clip(t))^{p/2} - ε^{p/2}` and `ε^{p/2} ≥ 0`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L147-L158
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L147-L158

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegPow_le_rpow_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N)
    (hp : 0 < p) :
    moserRegPow ε N p t ≤ (ε + t) ^ (p / 2) := by sorry
