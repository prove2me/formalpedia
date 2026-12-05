-- Prove2me | Theorems.hex_9b.hex_46.Thm_GlobalTheory_T_valuation_le_one_of_integral_trace
-- name    : GlobalTheory.T.valuation_le_one_of_integral_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:18:11.517713+00:00
-- url     : https://prove2.me/theorems/9b4604be-8664-54b6-ab19-39f73c4577e6
-- title:
--   T: valuation le one of integral trace
-- statement:
--   The T construction uses the valuation le one of integral trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationLeOneOfIntegralTraceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationLeOneOfIntegralTraceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ac.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTrace
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_b3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTraceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_le_one_of_integral_trace : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ B.P → ∀ c : E, (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * c))) → w.valuation E c ≤ 1 := by sorry
