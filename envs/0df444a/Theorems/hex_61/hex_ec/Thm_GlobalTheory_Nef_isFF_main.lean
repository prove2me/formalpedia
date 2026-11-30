-- Prove2me | Theorems.hex_61.hex_ec.Thm_GlobalTheory_Nef_isFF_main
-- name    : GlobalTheory.Nef.isFF_main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:02:52.742142+00:00
-- url     : https://prove2.me/theorems/61ecdf0f-0bf1-4daf-8afe-a63a424c74c0
-- title:
--   Nef: is FF main
-- statement:
--   The Nef construction uses the is FF main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionFieldOneVariableTranscendentalFiniteAndE.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionFieldOneVariableTranscendentalFiniteAndE.lean#L43-L57

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_19.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldOneVariableTranscendentalFiniteAndE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
open GlobalTheory GlobalTheory.Nef
open IntermediateField

theorem GlobalTheory.Nef.isFF_main : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsFF k F →
    (∀ x : F, Transcendental k x → FiniteDimensional k⟮x⟯ F) ∧
    ∀ (E : Type) [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E], IsFF k E := by sorry
