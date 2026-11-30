-- Prove2me | Theorems.hex_c3.hex_f6.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_____a726d6c9ec83
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder_____a726d6c9ec83
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:32:10.804783+00:00
-- url     : https://prove2.me/theorems/c3f6e111-ba24-5195-bb3c-d107ec12a0c6
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order     a726d6c9ec83: P2 M Formalism Wach Cohomology Facts Laurent Order     a726d6c9ec83
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order     a726d6c9ec83 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order     a726d6c9ec83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L177-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L177-L177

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder_____a726d6c9ec83 (m : ℤ) (y : LaurentSeries k) : P.ψ (Φ P m * y) = V k m * P.ψ y := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ψ_Φ» := P2M_Formalism_WachCohomologyFacts_LaurentOrder_____a726d6c9ec83
