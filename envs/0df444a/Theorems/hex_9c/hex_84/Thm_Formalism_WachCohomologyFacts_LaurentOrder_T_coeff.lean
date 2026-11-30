-- Prove2me | Theorems.hex_9c.hex_84.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_coeff
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.T_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:17:11.517009+00:00
-- url     : https://prove2.me/theorems/9c848507-ddff-5e2b-aa9d-59706af5f1f6
-- title:
--   Laurent Order: T coeff
-- statement:
--   The Laurent Order construction uses the T coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L282-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L282-L286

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
variable {ℓ : ℕ} (P : PsiData k ℓ)

theorem Formalism.WachCohomologyFacts.LaurentOrder.T_coeff {j : ℤ} {x : LaurentSeries k} (hx : Ord j x) :
    (P.γ x - x).coeff (j + 1) = (j : k) * P.c₀ * x.coeff j := by sorry
