-- Prove2me | Theorems.hex_cd.hex_6b.Thm_DeGiorgi_one_add_rpow_le_two_rpow_mul_one_add_rpow
-- name    : DeGiorgi.one_add_rpow_le_two_rpow_mul_one_add_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:28.976372+00:00
-- url     : https://prove2.me/theorems/cd6b7bd4-c3c9-5e5f-8b35-14f08d252a83
-- title:
--   De Giorgi: one add rpow le two rpow mul one add rpow
-- statement:
--   The De Giorgi construction uses the one add rpow le two rpow mul one add rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L157-L179
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L157-L179

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.one_add_rpow_le_two_rpow_mul_one_add_rpow
    {t p : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) :
    (1 + t) ^ p ≤ (2 : ℝ) ^ p * (1 + t ^ p) := by sorry
