-- Prove2me | Theorems.hex_bc.hex_98.Thm_DeGiorgi_exists_lt_one_ball_of_tsupport_subset_ball
-- name    : DeGiorgi.exists_lt_one_ball_of_tsupport_subset_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:46.702046+00:00
-- url     : https://prove2.me/theorems/bc980d00-db2b-5d07-9b66-8441896c1b13
-- title:
--   De Giorgi: exists lt one ball of tsupport subset ball
-- statement:
--   The De Giorgi construction uses the exists lt one ball of tsupport subset ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L540-L581
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L540-L581

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.exists_lt_one_ball_of_tsupport_subset_ball
    {η : E → ℝ} {s : ℝ}
    (hs : 0 < s)
    (_hs1 : s ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < s ∧ tsupport η ⊆ Metric.ball (0 : E) ρ := by sorry
