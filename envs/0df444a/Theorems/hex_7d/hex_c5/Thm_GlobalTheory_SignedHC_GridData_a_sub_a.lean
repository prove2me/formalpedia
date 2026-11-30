-- Prove2me | Theorems.hex_7d.hex_c5.Thm_GlobalTheory_SignedHC_GridData_a_sub_a
-- name    : GlobalTheory.SignedHC.GridData.a_sub_a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:38:42.230056+00:00
-- url     : https://prove2.me/theorems/7dc5705b-970f-403d-a5fa-202956ab0806
-- title:
--   Grid Data: a sub a
-- statement:
--   The Grid Data construction uses the a sub a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L831-L831
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L831-L831

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
open GlobalTheory.SignedHC.GridData
variable (G : GridData)

theorem GlobalTheory.SignedHC.GridData.a_sub_a (i j : ℕ) : G.a i - G.a j = ((j : ℚ) - i) * G.ga := by sorry
