-- Prove2me | Theorems.hex_b8.hex_c7.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___level1_a3a939df1234
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___level1_a3a939df1234
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:01.958502+00:00
-- url     : https://prove2.me/theorems/b8c73dde-a7d7-50d7-b98c-aa30afb41cbc
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   level1 a3a939df1234: P2 M Formalism Wach Cohomology Facts Laurent Order   level1 a3a939df1234
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   level1 a3a939df1234 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   level1 a3a939df1234 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L225-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L225-L245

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___level1_a3a939df1234 (hℓ : 1 ≤ ℓ) {b : ℤ} (hd : (ℓ : ℤ) ∣ b - 1) {x : LaurentSeries k} (hx : Ord b x)
    (hψ : P.ψ x = 0) : x.coeff b = 0 := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ψ_level1» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___level1_a3a939df1234
