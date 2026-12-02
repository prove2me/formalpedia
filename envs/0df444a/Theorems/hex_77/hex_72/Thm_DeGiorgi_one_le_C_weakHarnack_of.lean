-- Prove2me | Theorems.hex_77.hex_72.Thm_DeGiorgi_one_le_C_weakHarnack_of
-- name    : DeGiorgi.one_le_C_weakHarnack_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:50.167819+00:00
-- url     : https://prove2.me/theorems/7772226f-b34b-5ffd-9261-2b98612b476f
-- title:
--   De Giorgi: one le C weak Harnack of
-- statement:
--   The De Giorgi construction uses the one le C weak Harnack of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/ScaledBallEstimates.lean#L36-L40
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/ScaledBallEstimates.lean#L36-L40

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.one_le_C_weakHarnack_of : 1 ≤ C_weakHarnack_of d := by sorry
