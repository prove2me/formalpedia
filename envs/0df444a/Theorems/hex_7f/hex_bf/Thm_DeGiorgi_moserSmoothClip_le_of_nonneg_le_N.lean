-- Prove2me | Theorems.hex_7f.hex_bf.Thm_DeGiorgi_moserSmoothClip_le_of_nonneg_le_N
-- name    : DeGiorgi.moserSmoothClip_le_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:47:06.276091+00:00
-- url     : https://prove2.me/theorems/7fbfe4c1-b515-5cca-9f2b-0b11921d514f
-- title:
--   De Giorgi: moser Smooth Clip le of nonneg le N
-- statement:
--   For `0 ≤ t ≤ N`, the smooth clip satisfies `moserSmoothClip ε N t ≤ t`.
--   This uses the fact that `σ₁(N+1-t) = 1` when `t ≤ N` (since `N+1-t ≥ 1`),
--   so the formula reduces to `t · σ₀(t/ε)` which is `≤ t`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L116-L123
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L116-L123

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserSmoothClip_le_of_nonneg_le_N
    {ε N t : ℝ} (_hε : 0 < ε) (_hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N) :
    moserSmoothClip ε N t ≤ t := by sorry
