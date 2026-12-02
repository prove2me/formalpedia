-- Prove2me | Theorems.hex_da.hex_82.Thm_DeGiorgi_C_Moser_le_C_weakHarnack0
-- name    : DeGiorgi.C_Moser_le_C_weakHarnack0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:53:31.935628+00:00
-- url     : https://prove2.me/theorems/da825891-66dd-56ad-8b86-a55a035a2c9a
-- title:
--   De Giorgi: C Moser le C weak Harnack0
-- statement:
--   The De Giorgi construction uses the C Moser le C weak Harnack0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L31-L55
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L31-L55

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.C_Moser_le_C_weakHarnack0 :
    C_Moser d ≤ C_weakHarnack0 d := by sorry
