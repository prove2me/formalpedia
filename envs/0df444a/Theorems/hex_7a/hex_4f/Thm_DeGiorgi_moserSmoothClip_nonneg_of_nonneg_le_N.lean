-- Prove2me | Theorems.hex_7a.hex_4f.Thm_DeGiorgi_moserSmoothClip_nonneg_of_nonneg_le_N
-- name    : DeGiorgi.moserSmoothClip_nonneg_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:47:06.294025+00:00
-- url     : https://prove2.me/theorems/7a4fdb08-a5f3-520e-b7ed-e8e702925c4f
-- title:
--   De Giorgi: moser Smooth Clip nonneg of nonneg le N
-- statement:
--   For `0 ≤ t ≤ N`, the smooth clip is nonneg.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L126-L132
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L126-L132

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserSmoothClip_nonneg_of_nonneg_le_N
    {ε N t : ℝ} (_hε : 0 < ε) (_hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N) :
    0 ≤ moserSmoothClip ε N t := by sorry
