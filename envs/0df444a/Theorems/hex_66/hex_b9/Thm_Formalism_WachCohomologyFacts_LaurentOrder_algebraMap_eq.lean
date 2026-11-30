-- Prove2me | Theorems.hex_66.hex_b9.Thm_Formalism_WachCohomologyFacts_LaurentOrder_algebraMap_eq
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.algebraMap_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:18:39.166505+00:00
-- url     : https://prove2.me/theorems/66b9697c-8c49-4f73-9763-860632bbcee2
-- title:
--   Laurent Order: algebra Map eq
-- statement:
--   The Laurent Order construction uses the algebra Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L94-L97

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.algebraMap_eq (r : k) : algebraMap k (LaurentSeries k) r = HahnSeries.single 0 r := by sorry
