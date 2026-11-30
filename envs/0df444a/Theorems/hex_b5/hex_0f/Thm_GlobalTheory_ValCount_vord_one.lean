-- Prove2me | Theorems.hex_b5.hex_0f.Thm_GlobalTheory_ValCount_vord_one
-- name    : GlobalTheory.ValCount.vord_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:11:32.590992+00:00
-- url     : https://prove2.me/theorems/b50f8315-f417-491e-8b86-86d9f391d5f3
-- title:
--   Val Count: vord one
-- statement:
--   The Val Count construction uses the vord one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L54-L57

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]

theorem GlobalTheory.ValCount.vord_one (V : ValuationSubring L) : vord V 1 = 0 := by sorry
