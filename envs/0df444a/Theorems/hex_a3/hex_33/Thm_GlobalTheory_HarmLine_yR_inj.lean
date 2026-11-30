-- Prove2me | Theorems.hex_a3.hex_33.Thm_GlobalTheory_HarmLine_yR_inj
-- name    : GlobalTheory.HarmLine.yR_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:01:10.700054+00:00
-- url     : https://prove2.me/theorems/a3337830-4559-45ed-863a-ee2da55d6b72
-- title:
--   Harm Line: y R inj
-- statement:
--   The Harm Line construction uses the y R inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZRYRCover.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZRYRCover.lean#L16-L19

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

theorem GlobalTheory.HarmLine.yR_inj (m n p : ℕ) : Function.Injective (yR m n p) := by sorry
