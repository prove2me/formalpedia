-- Prove2me | Theorems.hex_4d.hex_88.Thm_DeGiorgi_localMoserBase_nonneg
-- name    : DeGiorgi.localMoserBase_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:19.513633+00:00
-- url     : https://prove2.me/theorems/4d8878f8-5bd4-5d75-b668-f1790497e04e
-- title:
--   De Giorgi: local Moser Base nonneg
-- statement:
--   The De Giorgi construction uses the local Moser Base nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/IterationConstants.lean#L24-L33
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/IterationConstants.lean#L24-L33

import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
set_option autoImplicit false
noncomputable section
open DeGiorgi

theorem DeGiorgi.localMoserBase_nonneg (d : ℕ) [NeZero d] : 0 ≤ localMoserBase d := by sorry
