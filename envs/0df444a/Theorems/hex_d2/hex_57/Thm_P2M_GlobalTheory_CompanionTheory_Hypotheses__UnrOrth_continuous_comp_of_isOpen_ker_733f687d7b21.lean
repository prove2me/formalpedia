-- Prove2me | Theorems.hex_d2.hex_57.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_continuous_comp_of_isOpen_ker_733f687d7b21
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_continuous_comp_of_isOpen_ker_733f687d7b21
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:10.91083+00:00
-- url     : https://prove2.me/theorems/d2579942-f333-5a47-8b66-d42df8330471
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth continuous comp of is Open ker 733f687d7b21: P2 M Global Theory Companion Theory Hypotheses  Unr Orth continuous comp of is Open ker 733f687d7b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth continuous comp of is Open ker 733f687d7b21 construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth continuous comp of is Open ker 733f687d7b21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L56-L66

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
variable {D : Type*} [Group D] {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_continuous_comp_of_isOpen_ker_733f687d7b21 [TopologicalSpace D] [IsTopologicalGroup D]
    {X : Type*} [TopologicalSpace X]
    (d : D →* Multiplicative (ZMod N)) (hd : IsOpen (d.ker : Set D))
    (F : Multiplicative (ZMod N) → X) : Continuous fun g => F (d g) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«continuous_comp_of_isOpen_ker» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_continuous_comp_of_isOpen_ker_733f687d7b21
