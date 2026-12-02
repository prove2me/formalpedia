-- Prove2me | Theorems.hex_76.hex_34.Thm_DeGiorgi_C_MoserAnchor_le_C_Moser
-- name    : DeGiorgi.C_MoserAnchor_le_C_Moser
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:37:03.329129+00:00
-- url     : https://prove2.me/theorems/763438a9-94aa-5fff-af06-7e4704ad57a5
-- title:
--   De Giorgi: C Moser Anchor le C Moser
-- statement:
--   The De Giorgi construction uses the C Moser Anchor le C Moser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Constants.lean#L53-L57
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Constants.lean#L53-L57

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_2c.hex_e4.Def_DeGiorgi_DeGiorgiIteration
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.C_MoserAnchor_le_C_Moser :
    C_MoserAnchor d ≤ C_Moser d := by sorry
