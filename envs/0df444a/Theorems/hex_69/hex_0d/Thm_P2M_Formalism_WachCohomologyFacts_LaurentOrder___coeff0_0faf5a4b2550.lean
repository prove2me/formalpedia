-- Prove2me | Theorems.hex_69.hex_0d.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___coeff0_0faf5a4b2550
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___coeff0_0faf5a4b2550
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:17:50.758075+00:00
-- url     : https://prove2.me/theorems/690dbba0-06a2-48f1-b560-a1c438441f29
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   coeff0 0faf5a4b2550: P2 M Formalism Wach Cohomology Facts Laurent Order   coeff0 0faf5a4b2550
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   coeff0 0faf5a4b2550 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   coeff0 0faf5a4b2550 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L141-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L141-L160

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___coeff0_0faf5a4b2550 (hℓ : 1 ≤ ℓ) {z : LaurentSeries k} (hz : Ord 0 z) :
    (P.ψ z).coeff 0 = z.coeff 0 + z.coeff 1 * ψ₁ P := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ψ_coeff0» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___coeff0_0faf5a4b2550
