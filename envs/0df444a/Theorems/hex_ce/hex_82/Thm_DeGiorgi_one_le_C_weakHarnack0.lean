-- Prove2me | Theorems.hex_ce.hex_82.Thm_DeGiorgi_one_le_C_weakHarnack0
-- name    : DeGiorgi.one_le_C_weakHarnack0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:53:35.515987+00:00
-- url     : https://prove2.me/theorems/ce82a2d5-f309-5b89-bf5e-dc57666ac5e6
-- title:
--   De Giorgi: one le C weak Harnack0
-- statement:
--   The De Giorgi construction uses the one le C weak Harnack0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L57-L59
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L57-L59

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.one_le_C_weakHarnack0 :
    1 ≤ C_weakHarnack0 d := by sorry
