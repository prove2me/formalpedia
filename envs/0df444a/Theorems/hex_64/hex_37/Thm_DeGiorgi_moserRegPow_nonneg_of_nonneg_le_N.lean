-- Prove2me | Theorems.hex_64.hex_37.Thm_DeGiorgi_moserRegPow_nonneg_of_nonneg_le_N
-- name    : DeGiorgi.moserRegPow_nonneg_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:47:25.459102+00:00
-- url     : https://prove2.me/theorems/64372614-0a55-5e89-88ff-321323a51df7
-- title:
--   De Giorgi: moser Reg Pow nonneg of nonneg le N
-- statement:
--   `moserRegPow ε N p t` is nonneg for `0 ≤ t ≤ N` and `0 ≤ p`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L135-L143
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L135-L143

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegPow_nonneg_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N)
    (hp : 0 ≤ p) :
    0 ≤ moserRegPow ε N p t := by sorry
