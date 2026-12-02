-- Prove2me | Theorems.hex_cc.hex_d8.Thm_DeGiorgi_localMoserBase_pos
-- name    : DeGiorgi.localMoserBase_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:19.17215+00:00
-- url     : https://prove2.me/theorems/ccd8dcc8-b87e-5de7-a2ea-d21c2de033bf
-- title:
--   De Giorgi: local Moser Base pos
-- statement:
--   The De Giorgi construction uses the local Moser Base pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/IterationConstants.lean#L35-L43
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/IterationConstants.lean#L35-L43

import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
set_option autoImplicit false
noncomputable section
open DeGiorgi

theorem DeGiorgi.localMoserBase_pos (d : ℕ) [NeZero d] (hd : 2 < (d : ℝ)) :
    0 < localMoserBase d := by sorry
