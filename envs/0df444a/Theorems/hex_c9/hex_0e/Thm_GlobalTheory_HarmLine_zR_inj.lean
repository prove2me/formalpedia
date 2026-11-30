-- Prove2me | Theorems.hex_c9.hex_0e.Thm_GlobalTheory_HarmLine_zR_inj
-- name    : GlobalTheory.HarmLine.zR_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:01:03.701915+00:00
-- url     : https://prove2.me/theorems/c90e7d72-f066-4c9b-a1bb-b80404cfde7b
-- title:
--   Harm Line: z R inj
-- statement:
--   The Harm Line construction uses the z R inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZRYRCover.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZRYRCover.lean#L11-L14

import Mathlib
import Definitions.hex_3a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZRYRCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HarmLine

theorem GlobalTheory.HarmLine.zR_inj (m n p : ℕ) : Function.Injective (zR m n p) := by sorry
