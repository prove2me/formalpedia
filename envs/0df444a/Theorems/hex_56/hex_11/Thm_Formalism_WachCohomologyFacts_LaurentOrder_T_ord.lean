-- Prove2me | Theorems.hex_56.hex_11.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_ord
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.T_ord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:21:32.937368+00:00
-- url     : https://prove2.me/theorems/5611b1c1-301e-4925-aec0-bbf782ac2c43
-- title:
--   Laurent Order: T ord
-- statement:
--   The Laurent Order construction uses the T ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L279-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L279-L280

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.T_ord {j : ℤ} {x : LaurentSeries k} (hx : Ord j x) : Ord (j + 1) (P.γ x - x) := by sorry
