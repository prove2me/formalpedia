-- Prove2me | Theorems.hex_8a.hex_82.Thm_GlobalTheory_OneTensorSpanTop_span_one_tmul_eq_top
-- name    : GlobalTheory.OneTensorSpanTop.span_one_tmul_eq_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:53:18.289643+00:00
-- url     : https://prove2.me/theorems/8a82f089-f6f5-4c4d-9c99-9e851a2f9f52
-- title:
--   One Tensor Span Top: span one tmul eq top
-- statement:
--   The One Tensor Span Top construction uses the span one tmul eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanOneTmulEqTopAlt.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanOneTmulEqTopAlt.lean#L7-L19

import Mathlib
import Definitions.hex_d0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanOneTmulEqTopAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneTensorSpanTop

theorem GlobalTheory.OneTensorSpanTop.span_one_tmul_eq_top (k : Type) [Field k] (C O : Type) [CommRing C] [Ring O]
    [Algebra C O] [Algebra C k] :
    Submodule.span k (Set.range fun (o : O) ↦ (1 : k) ⊗ₜ[C] o) = ⊤ := by sorry
