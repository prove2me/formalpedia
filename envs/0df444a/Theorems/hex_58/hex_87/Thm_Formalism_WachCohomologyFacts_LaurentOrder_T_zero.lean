-- Prove2me | Theorems.hex_58.hex_87.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_zero
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.T_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:28:57.203007+00:00
-- url     : https://prove2.me/theorems/58876197-fda7-43b0-9a05-a98628c31653
-- title:
--   Laurent Order: T zero
-- statement:
--   The Laurent Order construction uses the T zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L301-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L301-L353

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.T_zero (hℓ : 3 ≤ ℓ) {b : ℤ} (hd : (ℓ : ℤ) ∣ b) {x : LaurentSeries k} (hx : Ord b x)
    (hψ : P.ψ x = 0) :
    Ord (b + 2) (P.γ x - x) ∧ (P.γ x - x).coeff (b + 2) = -(P.c₀ / ψ₁ P) * x.coeff b := by sorry
