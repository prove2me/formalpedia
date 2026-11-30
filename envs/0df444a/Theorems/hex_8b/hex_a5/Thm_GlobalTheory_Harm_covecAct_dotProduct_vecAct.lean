-- Prove2me | Theorems.hex_8b.hex_a5.Thm_GlobalTheory_Harm_covecAct_dotProduct_vecAct
-- name    : GlobalTheory.Harm.covecAct_dotProduct_vecAct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:31:27.549725+00:00
-- url     : https://prove2.me/theorems/8ba59965-9481-45ce-ae4b-730853a09f34
-- title:
--   Harm: covec Act dot Product vec Act
-- statement:
--   The Harm construction uses the covec Act dot Product vec Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L372-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L372-L374

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.Harm.covecAct_dotProduct_vecAct (g : GL κ R) (ε φ : κ → R) :
    covecAct g ε ⬝ᵥ vecAct g φ = ε ⬝ᵥ φ := by sorry
