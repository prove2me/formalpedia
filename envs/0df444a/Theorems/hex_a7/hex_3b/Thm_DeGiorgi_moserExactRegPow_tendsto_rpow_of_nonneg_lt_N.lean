-- Prove2me | Theorems.hex_a7.hex_3b.Thm_DeGiorgi_moserExactRegPow_tendsto_rpow_of_nonneg_lt_N
-- name    : DeGiorgi.moserExactRegPow_tendsto_rpow_of_nonneg_lt_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:43.33417+00:00
-- url     : https://prove2.me/theorems/a73b8e72-ea80-54ba-9f36-ac43f1f74cbd
-- title:
--   De Giorgi: moser Exact Reg Pow tendsto rpow of nonneg lt N
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow tendsto rpow of nonneg lt N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L745-L772
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L745-L772

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPow_tendsto_rpow_of_nonneg_lt_N
    {N p t : ℝ}
    (ht0 : 0 ≤ t) (htN : t < N) (hp : 1 < p) :
    Tendsto (fun n : ℕ => moserExactRegPow (moserEpsSeq n) N p t)
      atTop (nhds (t ^ (p / 2))) := by sorry
