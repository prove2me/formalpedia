-- Prove2me | Theorems.hex_6b.hex_76.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_of_le_of_card_591727fbe378
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_of_le_of_card_591727fbe378
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:44.718985+00:00
-- url     : https://prove2.me/theorems/6b7653a5-5d7d-58b5-a7a2-8a429be6203f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth eq of le of card 591727fbe378: P2 M Global Theory Companion Theory Hypotheses  Unr Orth eq of le of card 591727fbe378
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth eq of le of card 591727fbe378 construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth eq of le of card 591727fbe378 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L427-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L427-L433

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_of_le_of_card_591727fbe378 {R X : Type*} [Semiring R] [AddCommMonoid X] [Module R X] [Finite X]
    {S T : Submodule R X} (h : S ≤ T) (hc : Nat.card T ≤ Nat.card S) : S = T := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«eq_of_le_of_card» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_of_le_of_card_591727fbe378
