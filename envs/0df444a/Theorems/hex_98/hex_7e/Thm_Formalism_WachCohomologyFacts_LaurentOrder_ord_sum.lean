-- Prove2me | Theorems.hex_98.hex_7e.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_sum
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.ord_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:27:33.908704+00:00
-- url     : https://prove2.me/theorems/987efb60-2923-4926-af21-2d22d33fc7ab
-- title:
--   Laurent Order: ord sum
-- statement:
--   The Laurent Order construction uses the ord sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L25-L32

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.ord_sum {ι : Type} (s : Finset ι) {j : ℤ} (f : ι → LaurentSeries k)
    (h : ∀ i ∈ s, Ord j (f i)) : Ord j (∑ i ∈ s, f i) := by sorry
