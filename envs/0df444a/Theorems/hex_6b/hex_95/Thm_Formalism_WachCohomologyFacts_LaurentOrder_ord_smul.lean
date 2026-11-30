-- Prove2me | Theorems.hex_6b.hex_95.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_smul
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.ord_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:27:30.726868+00:00
-- url     : https://prove2.me/theorems/6b95dfbf-9fab-5c3a-8f69-f6db2f6632f0
-- title:
--   Laurent Order: ord smul
-- statement:
--   The Laurent Order construction uses the ord smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L19-L20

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.ord_smul {j : ℤ} (r : k) {x : LaurentSeries k} (hx : Ord j x) : Ord j (r • x) := by sorry
