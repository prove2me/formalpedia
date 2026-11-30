-- Prove2me | Theorems.hex_65.hex_6e.Thm_GlobalTheory_DI_exists_isF_of_flatLift
-- name    : GlobalTheory.DI.exists_isF_of_flatLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T12:03:59.936068+00:00
-- url     : https://prove2.me/theorems/656eb0de-c598-44fb-9cc1-e656d0b030ba
-- title:
--   DI: exists is F of flat Lift
-- statement:
--   The DI construction uses the exists is F of flat Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/FrobLiftPsiNatCastMul.lean#L156-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/FrobLiftPsiNatCastMul.lean#L156-L183

import Mathlib
import Definitions.hex_bc.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFlatLift
import Definitions.hex_03.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusDerivationFactorsThroughKaehlerStatement
import Definitions.hex_76.hex_87.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_FrobLiftPsiNatCastMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.DI
variable {K : Type} [CommRing K]
variable {Kt : Type} [CommRing Kt] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (π : Kt →+* K) (F : Kt →+* Kt)
variable {p π F}

theorem GlobalTheory.DI.exists_isF_of_flatLift : ∀ {K Kt : Type} [CommRing K] [CommRing Kt] (p : ℕ) [Fact p.Prime] [CharP K p]
    (π : Kt →+* K) (F : Kt →+* Kt), IsFlatLift p π → IsFrob p π F → ∃ f, IsF p π F f := by sorry
