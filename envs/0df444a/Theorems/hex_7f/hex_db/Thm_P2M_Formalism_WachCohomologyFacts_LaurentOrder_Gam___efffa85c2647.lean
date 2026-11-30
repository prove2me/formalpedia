-- Prove2me | Theorems.hex_7f.hex_db.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_Gam___efffa85c2647
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder_Gam___efffa85c2647
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:15.763795+00:00
-- url     : https://prove2.me/theorems/7fdbd733-4a74-4254-8944-ec79a937f1d4
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order Gam   efffa85c2647: P2 M Formalism Wach Cohomology Facts Laurent Order Gam   efffa85c2647
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order Gam   efffa85c2647 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order Gam   efffa85c2647 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L396-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L396-L401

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
variable {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder_Gam___efffa85c2647 {x : Fin n → LaurentSeries k} (hx : ∀ j, P.ψ (x j) = 0) (m : Fin n) :
    P.ψ ((Gam P g x - x) m) = 0 := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«Gam_ψ» := P2M_Formalism_WachCohomologyFacts_LaurentOrder_Gam___efffa85c2647
