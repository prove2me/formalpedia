-- Prove2me | Theorems.hex_bd.hex_8a.Thm_GlobalTheory_ValCount_vord_eq_zero_of_mem
-- name    : GlobalTheory.ValCount.vord_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:43:42.521199+00:00
-- url     : https://prove2.me/theorems/bd8a5cac-95e2-47a5-96cf-8d36716f693a
-- title:
--   Val Count: vord eq zero of mem
-- statement:
--   The Val Count construction uses the vord eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L83-L85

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

theorem GlobalTheory.ValCount.vord_eq_zero_of_mem (V : ValuationSubring L) {x : L} (h0 : x ≠ 0) (hx : x ∈ V) (hx' : x⁻¹ ∈ V) :
    vord V x = 0 := by sorry
