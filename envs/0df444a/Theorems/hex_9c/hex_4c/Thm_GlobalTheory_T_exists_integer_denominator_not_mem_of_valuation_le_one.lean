-- Prove2me | Theorems.hex_9c.hex_4c.Thm_GlobalTheory_T_exists_integer_denominator_not_mem_of_valuation_le_one
-- name    : GlobalTheory.T.exists_integer_denominator_not_mem_of_valuation_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:31:45.587805+00:00
-- url     : https://prove2.me/theorems/9c4cbb47-2dc3-562b-8374-438540a932ff
-- title:
--   T: exists integer denominator not mem of valuation le one
-- statement:
--   The T construction uses the exists integer denominator not mem of valuation le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegerDenominatorNotMemOfValuationLeOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegerDenominatorNotMemOfValuationLeOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerDenominatorNotMemOfValuationLeOne
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_23.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerDenominatorNotMemOfValuationLeOneStatement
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

theorem GlobalTheory.T.exists_integer_denominator_not_mem_of_valuation_le_one : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a : E), w.valuation E a ≤ 1 → ∃ s : 𝓞 E, s ∉ w.asIdeal ∧ ∃ r : 𝓞 E, (s : E) * a = r := by sorry
