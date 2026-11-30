-- Prove2me | Theorems.hex_9c.hex_ec.Thm_Formalism_WachCohomologyFacts_LaurentOrder_V_ne_zero
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.V_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:17:13.455217+00:00
-- url     : https://prove2.me/theorems/9cec3942-90be-5e20-82ce-bf8e3b7c3b23
-- title:
--   Laurent Order: V ne zero
-- statement:
--   The Laurent Order construction uses the V ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L89-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L89-L89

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.V_ne_zero (m : ℤ) : V k m ≠ 0 := by sorry
