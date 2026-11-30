-- Prove2me | Theorems.hex_6d.hex_b6.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_zero
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.Gam_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:17:04.151968+00:00
-- url     : https://prove2.me/theorems/6db69aed-6990-58a4-8d4d-9f4ff2f7954c
-- title:
--   Laurent Order: Gam zero
-- statement:
--   The Laurent Order construction uses the Gam zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L411-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L411-L413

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
variable {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)

theorem Formalism.WachCohomologyFacts.LaurentOrder.Gam_zero : Gam P g (0 : Fin n → LaurentSeries k) = 0 := by sorry
