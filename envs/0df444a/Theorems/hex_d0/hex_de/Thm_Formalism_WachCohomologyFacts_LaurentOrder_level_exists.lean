-- Prove2me | Theorems.hex_d0.hex_de.Thm_Formalism_WachCohomologyFacts_LaurentOrder_level_exists
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.level_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:18:30.186555+00:00
-- url     : https://prove2.me/theorems/d0de0f90-a75f-5119-b975-b14aaa1efc2c
-- title:
--   Laurent Order: level exists
-- statement:
--   The Laurent Order construction uses the level exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L193-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L193-L199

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.level_exists (hℓ : 1 ≤ ℓ) (b : ℤ) :
    ∃ m c : ℤ, b = ℓ * m + c ∧ 2 - (ℓ : ℤ) ≤ c ∧ c ≤ 1 := by sorry
