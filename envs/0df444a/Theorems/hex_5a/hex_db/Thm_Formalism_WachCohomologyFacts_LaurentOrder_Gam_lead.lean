-- Prove2me | Theorems.hex_5a.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_lead
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.Gam_lead
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:17:34.077799+00:00
-- url     : https://prove2.me/theorems/5adbe29a-e32e-4d72-b9d8-f45f1e146d8f
-- title:
--   Laurent Order: Gam lead
-- statement:
--   The Laurent Order construction uses the Gam lead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L441-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L441-L449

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.Gam_lead (hℓ : 3 ≤ ℓ) {b : ℤ} {x : Fin n → LaurentSeries k} (hx : XS P b x) (m : Fin n) :
    Ord (cb ℓ b) ((Gam P g x - x) m) ∧
      ((Gam P g x - x) m).coeff (cb ℓ b) = κ P b * (x m).coeff b := by sorry
