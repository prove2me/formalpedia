-- Prove2me | Theorems.hex_86.hex_d7.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___mul_neg_effabd96446b
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___mul_neg_effabd96446b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:27.334944+00:00
-- url     : https://prove2.me/theorems/86d7b294-57d5-4023-b2b5-adb01729ac6a
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   mul neg effabd96446b: P2 M Formalism Wach Cohomology Facts Laurent Order   mul neg effabd96446b
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   mul neg effabd96446b construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   mul neg effabd96446b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L172-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L172-L173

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___mul_neg_effabd96446b (m : ℤ) : Φ P m * Φ P (-m) = 1 := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«Φ_mul_neg» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___mul_neg_effabd96446b
