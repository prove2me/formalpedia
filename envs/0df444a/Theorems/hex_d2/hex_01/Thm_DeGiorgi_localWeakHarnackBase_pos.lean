-- Prove2me | Theorems.hex_d2.hex_01.Thm_DeGiorgi_localWeakHarnackBase_pos
-- name    : DeGiorgi.localWeakHarnackBase_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:18.181903+00:00
-- url     : https://prove2.me/theorems/d2016185-5a03-52da-bdf0-0d797594761a
-- title:
--   De Giorgi: local Weak Harnack Base pos
-- statement:
--   The De Giorgi construction uses the local Weak Harnack Base pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/IterationConstants.lean#L45-L52
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/IterationConstants.lean#L45-L52

import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
set_option autoImplicit false
noncomputable section
open DeGiorgi

theorem DeGiorgi.localWeakHarnackBase_pos (d : ℕ) [NeZero d] :
    0 < localWeakHarnackBase d := by sorry
