-- Prove2me | Theorems.hex_ae.hex_a2.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_pres
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.Gam_pres
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:28:55.046364+00:00
-- url     : https://prove2.me/theorems/aea231e6-e74c-4993-a8b2-19f5bec1a92a
-- title:
--   Laurent Order: Gam pres
-- statement:
--   The Laurent Order construction uses the Gam pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L436-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L436-L439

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.Gam_pres (hℓ : 1 ≤ ℓ) {b : ℤ} {x : Fin n → LaurentSeries k} (hx : ∀ j, Ord b (x j))
    (m : Fin n) : Ord b ((Gam P g x - x) m) := by sorry
