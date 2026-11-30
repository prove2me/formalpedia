-- Prove2me | Theorems.hex_c0.hex_ee.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_sub
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.Gam_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:28:56.996148+00:00
-- url     : https://prove2.me/theorems/c0eee15d-5971-4d08-aa56-8d2f407cbf53
-- title:
--   Laurent Order: Gam sub
-- statement:
--   The Laurent Order construction uses the Gam sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L407-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L407-L409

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.Gam_sub (x y : Fin n → LaurentSeries k) : Gam P g (x - y) = Gam P g x - Gam P g y := by sorry
