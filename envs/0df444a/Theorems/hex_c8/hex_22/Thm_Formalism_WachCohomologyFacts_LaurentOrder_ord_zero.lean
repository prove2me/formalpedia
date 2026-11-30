-- Prove2me | Theorems.hex_c8.hex_22.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_zero
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.ord_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:16:06.936795+00:00
-- url     : https://prove2.me/theorems/c8220352-7356-558a-be8a-b41d1aad3d26
-- title:
--   Laurent Order: ord zero
-- statement:
--   The Laurent Order construction uses the ord zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L11-L11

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.ord_zero (j : ℤ) : Ord j (0 : LaurentSeries k) := by sorry
