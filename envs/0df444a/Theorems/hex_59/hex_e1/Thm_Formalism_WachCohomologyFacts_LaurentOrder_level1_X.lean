-- Prove2me | Theorems.hex_59.hex_e1.Thm_Formalism_WachCohomologyFacts_LaurentOrder_level1_X
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.level1_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:18:28.770654+00:00
-- url     : https://prove2.me/theorems/59e12231-f670-569b-b5b9-0619e790bcd8
-- title:
--   Laurent Order: level1 X
-- statement:
--   The Laurent Order construction uses the level1 X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L452-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L452-L454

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
omit hg

theorem Formalism.WachCohomologyFacts.LaurentOrder.level1_X (hℓ : 1 ≤ ℓ) {b : ℤ} (hd : (ℓ : ℤ) ∣ b - 1) {x : Fin n → LaurentSeries k}
    (hx : XS P b x) : XS P (b + 1) x := by sorry
