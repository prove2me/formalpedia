-- Prove2me | Theorems.hex_9c.hex_3a.Thm_Formalism_WachCohomologyFacts_LaurentOrder_XS_mono
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.XS_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:41:18.997337+00:00
-- url     : https://prove2.me/theorems/9c3ac8b7-0220-5f6f-88f7-338392538603
-- title:
--   Laurent Order: XS mono
-- statement:
--   The Laurent Order construction uses the XS mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L430-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L430-L431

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
variable {ℓ : ℕ} (P : PsiData k ℓ) {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)

theorem Formalism.WachCohomologyFacts.LaurentOrder.XS_mono {b c : ℤ} {x : Fin n → LaurentSeries k} (hx : XS P b x) (h : c ≤ b) : XS P c x := by sorry
