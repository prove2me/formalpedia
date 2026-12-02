-- Prove2me | Theorems.hex_75.hex_82.Thm_DeGiorgi_deGiorgiCutoffTestGeneral_hasCompactSupport
-- name    : DeGiorgi.deGiorgiCutoffTestGeneral_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:40.126275+00:00
-- url     : https://prove2.me/theorems/7582e047-eb7c-4d4b-97eb-cfe838f28dfd
-- title:
--   De Giorgi: de Giorgi Cutoff Test General has Compact Support
-- statement:
--   The De Giorgi construction uses the de Giorgi Cutoff Test General has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L69-L73
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L69-L73

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.deGiorgiCutoffTestGeneral_hasCompactSupport
    {η u : E → ℝ} {k : ℝ}
    (hη_comp : HasCompactSupport η) :
    HasCompactSupport (deGiorgiCutoffTestGeneral η u k) := by sorry
