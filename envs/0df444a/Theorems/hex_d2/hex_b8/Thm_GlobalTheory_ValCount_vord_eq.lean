-- Prove2me | Theorems.hex_d2.hex_b8.Thm_GlobalTheory_ValCount_vord_eq
-- name    : GlobalTheory.ValCount.vord_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:28:19.874697+00:00
-- url     : https://prove2.me/theorems/d2b89043-367d-4fc0-a023-9e87229aaa8b
-- title:
--   Val Count: vord eq
-- statement:
--   The Val Count construction uses the vord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L44-L45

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

theorem GlobalTheory.ValCount.vord_eq (V : ValuationSubring L) [h : IsDiscreteValuationRing V] (x : L) :
    vord V x = WithZero.log (Ring.ordFrac V x) := by sorry
