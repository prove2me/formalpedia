-- Prove2me | Theorems.hex_c3.hex_45.Thm_Formalism_WachCohomologyFacts_LaurentOrder_V_mul_neg
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.V_mul_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:33:02.019668+00:00
-- url     : https://prove2.me/theorems/c345d4a1-533d-466f-bbe7-051b7f0d3684
-- title:
--   Laurent Order: V mul neg
-- statement:
--   The Laurent Order construction uses the V mul neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L86-L87

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]

theorem Formalism.WachCohomologyFacts.LaurentOrder.V_mul_neg (m : ℤ) : V k m * V k (-m) = 1 := by sorry
