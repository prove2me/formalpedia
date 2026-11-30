-- Prove2me | Theorems.hex_af.hex_96.Thm_GlobalTheory_mixedSpace_traceForm_nondegenerate
-- name    : GlobalTheory.mixedSpace_traceForm_nondegenerate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:46:07.836946+00:00
-- url     : https://prove2.me/theorems/af96679a-e8c3-4259-aa1b-b81254f8f341
-- title:
--   Global Theory: mixed Space trace Form nondegenerate
-- statement:
--   The Global Theory construction uses the mixed Space trace Form nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedSpaceTraceFormNondegenerate.lean#L27-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedSpaceTraceFormNondegenerate.lean#L27-L46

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

theorem GlobalTheory.mixedSpace_traceForm_nondegenerate :
    ∀ (F : Type) [Field F] [NumberField F] (ξ : mixedEmbedding.mixedSpace F),
    (∀ η : mixedEmbedding.mixedSpace F,
      Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (ξ * η) = 0) → ξ = 0 := by sorry
