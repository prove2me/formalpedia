-- Prove2me | Theorems.hex_4d.hex_f9.Thm_DeGiorgi_moserDecayRatio_sum_le_half_dim
-- name    : DeGiorgi.moserDecayRatio_sum_le_half_dim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:53:31.972151+00:00
-- url     : https://prove2.me/theorems/4df9e48e-d64a-59d3-af60-634979848841
-- title:
--   De Giorgi: moser Decay Ratio sum le half dim
-- statement:
--   Auxiliary geometric-product bound for the explicit Moser majorant.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L373-L393
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L373-L393

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserDecayRatio_sum_le_half_dim
    (hd : 2 < (d : ℝ)) (n : ℕ) :
    Finset.sum (Finset.range n) (fun i => moserDecayRatio d ^ i) ≤ (d : ℝ) / 2 := by sorry
