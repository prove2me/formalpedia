-- Prove2me | Theorems.hex_bf.hex_94.Thm_GlobalTheory_SignedHC_HeInterlace_flip
-- name    : GlobalTheory.SignedHC.HeInterlace.flip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:34:07.001208+00:00
-- url     : https://prove2.me/theorems/bf94cc3f-bf2d-4d6e-a8eb-9bf60ffc5d8c
-- title:
--   He Interlace: flip
-- statement:
--   The He Interlace construction uses the flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L556-L574
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L556-L574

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

theorem GlobalTheory.SignedHC.HeInterlace.flip {S T : SPar} (h : HeInterlace S T) : HeInterlace (flip S) (flip T) := by sorry
