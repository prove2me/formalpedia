-- Prove2me | Theorems.hex_7f.hex_5c.Thm_Formalism_WachCohomologyFacts_LaurentOrder_surj_step
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.surj_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:42:00.22074+00:00
-- url     : https://prove2.me/theorems/7f5cf05e-c619-41d0-a6e5-b37971082dcf
-- title:
--   Laurent Order: surj step
-- statement:
--   The Laurent Order construction uses the surj step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L478-L515
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L478-L515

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
variable (hg : ∀ i j, Ord 1 (g i j - if i = j then 1 else 0))
include hg

theorem Formalism.WachCohomologyFacts.LaurentOrder.surj_step [CharP k ℓ] (hℓ : 5 ≤ ℓ) {a : ℤ} (ha : ¬ (ℓ : ℤ) ∣ a - 1) {c : ℤ} (hc : a + 1 ≤ c)
    {r : Fin n → LaurentSeries k} (hr : XS P c r) :
    ∃ D : Fin n → LaurentSeries k, XS P a D ∧ (∀ j, Ord (c - 2) (D j)) ∧
      XS P (c + 1) (r - (Gam P g D - D)) := by sorry
