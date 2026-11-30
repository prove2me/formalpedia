-- Prove2me | Theorems.hex_94.hex_26.Thm_GlobalTheory_ValCount_vord_of_isUnit
-- name    : GlobalTheory.ValCount.vord_of_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:28:40.648401+00:00
-- url     : https://prove2.me/theorems/9426f2d1-5230-414f-a6f4-5a32949b51df
-- title:
--   Val Count: vord of is Unit
-- statement:
--   The Val Count construction uses the vord of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L77-L81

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

theorem GlobalTheory.ValCount.vord_of_isUnit (V : ValuationSubring L) {a : V} (ha : IsUnit a) : vord V (a : L) = 0 := by sorry
