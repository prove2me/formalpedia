-- Prove2me | Theorems.hex_69.hex_9d.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___cont_365264b1d5a8
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___cont_365264b1d5a8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:50.9503+00:00
-- url     : https://prove2.me/theorems/699d5b13-5b61-4eae-b39e-766f44315eaa
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   cont 365264b1d5a8: P2 M Formalism Wach Cohomology Facts Laurent Order   cont 365264b1d5a8
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   cont 365264b1d5a8 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   cont 365264b1d5a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L218-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L218-L223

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___cont_365264b1d5a8 (hℓ : 2 ≤ ℓ) (N : ℤ) {x : LaurentSeries k} (hx : Ord (ℓ * N) x) : Ord N (P.ψ x) := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ψ_cont» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___cont_365264b1d5a8
