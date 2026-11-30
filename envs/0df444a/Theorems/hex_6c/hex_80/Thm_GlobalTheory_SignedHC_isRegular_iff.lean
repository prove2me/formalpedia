-- Prove2me | Theorems.hex_6c.hex_80.Thm_GlobalTheory_SignedHC_isRegular_iff
-- name    : GlobalTheory.SignedHC.isRegular_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:15.158569+00:00
-- url     : https://prove2.me/theorems/6c805dae-630f-57e0-bf08-eb2ba1be8a77
-- title:
--   Signed HC: is Regular iff
-- statement:
--   The Signed HC construction uses the is Regular iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L108-L109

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

theorem GlobalTheory.SignedHC.isRegular_iff {S : SPar} : IsRegular S ↔ ∃ E sg, S = ofSign E sg := by sorry
