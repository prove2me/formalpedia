-- Prove2me | Theorems.hex_c8.hex_cd.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Eg_ord
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.Eg_ord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:17:22.43828+00:00
-- url     : https://prove2.me/theorems/c8cda3d9-5f41-4383-befd-c8575370e042
-- title:
--   Laurent Order: Eg ord
-- statement:
--   The Laurent Order construction uses the Eg ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L388-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L388-L394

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.Eg_ord (hg : ∀ i j, Ord 1 (g i j - if i = j then 1 else 0)) {b : ℤ}
    {x : Fin n → LaurentSeries k} (hx : ∀ j, Ord b (x j)) (m : Fin n) :
    Ord (b + ℓ) (Eg P g x m) := by sorry
