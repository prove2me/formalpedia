-- Prove2me | Theorems.hex_58.hex_7e.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___decomp_a98dfe59332d
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___decomp_a98dfe59332d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:17:02.858874+00:00
-- url     : https://prove2.me/theorems/587e9b52-3c89-44e5-8b11-6a3debc0d570
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   decomp a98dfe59332d: P2 M Formalism Wach Cohomology Facts Laurent Order   decomp a98dfe59332d
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   decomp a98dfe59332d construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   decomp a98dfe59332d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L189-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L189-L191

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___decomp_a98dfe59332d (m : ℤ) (x : LaurentSeries k) : P.ψ x = V k m * P.ψ (Φ P (-m) * x) := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ψ_decomp» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___decomp_a98dfe59332d
