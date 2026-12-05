-- Prove2me | Theorems.hex_c8.hex_8d.Thm_GlobalTheory_T_exists_inverseDifferent_max_valuation
-- name    : GlobalTheory.T.exists_inverseDifferent_max_valuation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:31:13.614706+00:00
-- url     : https://prove2.me/theorems/c88de674-3b7b-5c60-bfb2-4f355557d132
-- title:
--   T: exists inverse Different max valuation
-- statement:
--   The T construction uses the exists inverse Different max valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentMaxValuationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentMaxValuationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentMaxValuation
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_2a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentMaxValuationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_inverseDifferent_max_valuation : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)), ∃ e : E, e ≠ 0 ∧ (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * e))) ∧ ∀ f : E, (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * f))) → w.valuation E f ≤ w.valuation E e := by sorry
