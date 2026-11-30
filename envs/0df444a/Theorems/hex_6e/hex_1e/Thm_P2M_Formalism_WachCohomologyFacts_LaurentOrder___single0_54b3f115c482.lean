-- Prove2me | Theorems.hex_6e.hex_1e.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___single0_54b3f115c482
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___single0_54b3f115c482
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:38.368497+00:00
-- url     : https://prove2.me/theorems/6e1ea89f-dffb-44f9-a61e-fe5b2ccad9cf
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   single0 54b3f115c482: P2 M Formalism Wach Cohomology Facts Laurent Order   single0 54b3f115c482
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   single0 54b3f115c482 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   single0 54b3f115c482 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L109-L110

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___single0_54b3f115c482 (r : k) : P.φ (HahnSeries.single 0 r) = HahnSeries.single 0 r := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«φ_single0» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___single0_54b3f115c482
