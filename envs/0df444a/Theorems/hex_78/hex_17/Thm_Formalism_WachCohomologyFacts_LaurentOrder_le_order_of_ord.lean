-- Prove2me | Theorems.hex_78.hex_17.Thm_Formalism_WachCohomologyFacts_LaurentOrder_le_order_of_ord
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.le_order_of_ord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:18:48.044159+00:00
-- url     : https://prove2.me/theorems/78170cc4-93bc-444a-b7eb-e2da407cdd97
-- title:
--   Laurent Order: le order of ord
-- statement:
--   The Laurent Order construction uses the le order of ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L43-L46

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.le_order_of_ord {j : ℤ} {x : LaurentSeries k} (hx0 : x ≠ 0) (hx : Ord j x) : j ≤ x.order := by sorry
