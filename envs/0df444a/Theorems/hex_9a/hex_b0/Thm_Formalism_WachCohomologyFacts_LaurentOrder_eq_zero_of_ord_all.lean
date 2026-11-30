-- Prove2me | Theorems.hex_9a.hex_b0.Thm_Formalism_WachCohomologyFacts_LaurentOrder_eq_zero_of_ord_all
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.eq_zero_of_ord_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:18:57.731807+00:00
-- url     : https://prove2.me/theorems/9ab09bd9-be22-4c0d-bff2-9fe9a4324429
-- title:
--   Laurent Order: eq zero of ord all
-- statement:
--   The Laurent Order construction uses the eq zero of ord all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L40-L41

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.eq_zero_of_ord_all {x : LaurentSeries k} (h : ∀ j, Ord j x) : x = 0 := by sorry
