-- Prove2me | Theorems.hex_9e.hex_0a.Thm_GlobalTheory_EtC_isExcisionNbhd_self
-- name    : GlobalTheory.EtC.isExcisionNbhd_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:59:50.99318+00:00
-- url     : https://prove2.me/theorems/9e0a4eb7-bc72-5ddf-9684-4c58dd78eeb0
-- title:
--   Et C: is Excision Nbhd self
-- statement:
--   The Et C construction uses the is Excision Nbhd self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdSelf.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdSelf.lean#L9-L10

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.isExcisionNbhd_self (A : Type) [CommRing A] (f : A) : IsExcisionNbhd A A f := by sorry
