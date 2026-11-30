-- Prove2me | Theorems.hex_50.hex_f9.Thm_GlobalTheory_GraphIntertwiner_inlL_apply
-- name    : GlobalTheory.GraphIntertwiner.inlL_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:54:27.617052+00:00
-- url     : https://prove2.me/theorems/50f96e9d-28ae-4f81-9462-b26b94071007
-- title:
--   Graph Intertwiner: inl L apply
-- statement:
--   The Graph Intertwiner construction uses the inl L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinerNonzeroOnGeneratingSet.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinerNonzeroOnGeneratingSet.lean#L30-L32

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GraphIntertwiner

theorem GlobalTheory.GraphIntertwiner.inlL_apply {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : H) :
    inlL H V x = WithLp.toLp 2 (x, 0) := by sorry
