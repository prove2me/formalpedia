-- Prove2me | Theorems.hex_b1.hex_b3.Thm_DeGiorgi_moserRegPow_sq_le_rpow_of_nonneg_le_N
-- name    : DeGiorgi.moserRegPow_sq_le_rpow_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:48:23.138919+00:00
-- url     : https://prove2.me/theorems/b1b3f035-1463-50a1-a577-9731608d88d1
-- title:
--   De Giorgi: moser Reg Pow sq le rpow of nonneg le N
-- statement:
--   `moserRegPow ε N p t ^ 2 ≤ (ε + t) ^ p` for `0 ≤ t ≤ N` and `1 < p`.
--   Since `0 ≤ moserRegPow ≤ (ε + t)^{p/2}`, squaring gives `≤ ((ε + t)^{p/2})^2 = (ε + t)^p`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L162-L176
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L162-L176

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegPow_sq_le_rpow_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N)
    (hp : 1 < p) :
    moserRegPow ε N p t ^ 2 ≤ (ε + t) ^ p := by sorry
