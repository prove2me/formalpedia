-- Prove2me | Theorems.hex_76.hex_01.Thm_DeGiorgi_C_DeGiorgi_subsolution_normalized_sq_le_C_Moser
-- name    : DeGiorgi.C_DeGiorgi_subsolution_normalized_sq_le_C_Moser
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:37:03.477627+00:00
-- url     : https://prove2.me/theorems/76013628-ceea-5e8b-9911-9e544604aff4
-- title:
--   De Giorgi: C De Giorgi subsolution normalized sq le C Moser
-- statement:
--   The De Giorgi construction uses the C De Giorgi subsolution normalized sq le C Moser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Constants.lean#L62-L66
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Constants.lean#L62-L66

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_2c.hex_e4.Def_DeGiorgi_DeGiorgiIteration
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.C_DeGiorgi_subsolution_normalized_sq_le_C_Moser :
    (C_DeGiorgi_subsolution_normalized d) ^ 2 ≤ C_Moser d := by sorry
