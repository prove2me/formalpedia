-- Prove2me | Theorems.hex_77.hex_ec.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_sub_eq
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.Gam_sub_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:17:18.2944+00:00
-- url     : https://prove2.me/theorems/77ec4aed-7385-493b-81af-282b99f474fb
-- title:
--   Laurent Order: Gam sub eq
-- statement:
--   The Laurent Order construction uses the Gam sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L382-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L382-L386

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.Gam_sub_eq (x : Fin n → LaurentSeries k) (m : Fin n) :
    (Gam P g x - x) m = (P.γ (x m) - x m) + Eg P g x m := by sorry
