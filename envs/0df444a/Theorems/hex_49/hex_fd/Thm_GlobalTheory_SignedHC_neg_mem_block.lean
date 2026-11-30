-- Prove2me | Theorems.hex_49.hex_fd.Thm_GlobalTheory_SignedHC_neg_mem_block
-- name    : GlobalTheory.SignedHC.neg_mem_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:19:40.891212+00:00
-- url     : https://prove2.me/theorems/49fd5cab-bf06-527c-88e5-9ab5cb75d6f9
-- title:
--   Signed HC: neg mem block
-- statement:
--   The Signed HC construction uses the neg mem block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L290-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L290-L298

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

theorem GlobalTheory.SignedHC.neg_mem_block {c x : ℚ} {t : ℕ} : -x ∈ TPar.block (-c) t ↔ x ∈ TPar.block c t := by sorry
