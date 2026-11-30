-- Prove2me | Theorems.hex_98.hex_d0.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___sub___72e1e824243c
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___sub___72e1e824243c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:07.998882+00:00
-- url     : https://prove2.me/theorems/98d06e33-0444-586b-9a47-8aa13b48e784
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   sub   72e1e824243c: P2 M Formalism Wach Cohomology Facts Laurent Order   sub   72e1e824243c
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   sub   72e1e824243c construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   sub   72e1e824243c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L378-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L378-L380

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___sub___72e1e824243c (j m : Fin n) :
    P.φ (g j m - if j = m then 1 else 0) = P.φ (g j m) - if j = m then 1 else 0 := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«φ_sub_δ» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___sub___72e1e824243c
