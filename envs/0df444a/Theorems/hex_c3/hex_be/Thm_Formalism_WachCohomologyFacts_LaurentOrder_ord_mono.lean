-- Prove2me | Theorems.hex_c3.hex_be.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mono
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.ord_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:16:06.098739+00:00
-- url     : https://prove2.me/theorems/c3be6818-264c-411d-bb2d-07dafc0e7efe
-- title:
--   Laurent Order: ord mono
-- statement:
--   The Laurent Order construction uses the ord mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L22-L23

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.ord_mono {i j : ℤ} {x : LaurentSeries k} (hx : Ord j x) (h : i ≤ j) : Ord i x := by sorry
