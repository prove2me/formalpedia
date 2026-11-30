-- Prove2me | Theorems.hex_94.hex_80.Thm_GlobalTheory_mixedSpace_trace_eq
-- name    : GlobalTheory.mixedSpace_trace_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:56.071321+00:00
-- url     : https://prove2.me/theorems/9480cb04-7efc-4b36-9263-350900619475
-- title:
--   Global Theory: mixed Space trace eq
-- statement:
--   The Global Theory construction uses the mixed Space trace eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedSpaceTraceFormNondegenerate.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedSpaceTraceFormNondegenerate.lean#L8-L23

import Mathlib
import Definitions.hex_6c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceTraceFormNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
open Classical

theorem GlobalTheory.mixedSpace_trace_eq (F : Type) [Field F] [NumberField F]
    (x : mixedEmbedding.mixedSpace F) :
    Algebra.trace ℝ (mixedEmbedding.mixedSpace F) x =
      ∑ w, x.1 w + ∑ w, 2 * (x.2 w).re := by sorry
