-- Prove2me | Theorems.hex_d6.hex_79.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___ne_8e3ef08d76c7
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___ne_8e3ef08d76c7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:32:18.167315+00:00
-- url     : https://prove2.me/theorems/d67904af-a0bc-582e-8d2a-2b5effd5c305
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   ne 8e3ef08d76c7: P2 M Formalism Wach Cohomology Facts Laurent Order   ne 8e3ef08d76c7
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   ne 8e3ef08d76c7 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   ne 8e3ef08d76c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L362-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L362-L368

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___ne_8e3ef08d76c7 [CharP k ℓ] (hℓ : 2 ≤ ℓ) (b : ℤ) : κ P b ≠ 0 := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«κ_ne» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___ne_8e3ef08d76c7
