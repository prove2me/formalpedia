-- Prove2me | Theorems.hex_c0.hex_1f.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___surj_5a40e5a1ff46
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___surj_5a40e5a1ff46
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:32:41.193328+00:00
-- url     : https://prove2.me/theorems/c01f55c4-2917-4448-a7b0-9bf5db64098a
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   surj 5a40e5a1ff46: P2 M Formalism Wach Cohomology Facts Laurent Order   surj 5a40e5a1ff46
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   surj 5a40e5a1ff46 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   surj 5a40e5a1ff46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L124-L129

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___surj_5a40e5a1ff46 {c : ℤ} (h1 : 2 - (ℓ : ℤ) ≤ c) (h2 : c ≤ 1) {y : LaurentSeries k} (hy : Ord 0 y) :
    ∃ z, Ord c z ∧ P.ψ z = y := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ψ_surj» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___surj_5a40e5a1ff46
