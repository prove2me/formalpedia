-- Prove2me | Theorems.hex_bb.hex_03.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exact_annihilators_abccd1bc04c1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exact_annihilators_abccd1bc04c1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:56.923814+00:00
-- url     : https://prove2.me/theorems/bb03a8f7-5555-594b-b2e8-a3240220a197
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth exact annihilators abccd1bc04c1: P2 M Global Theory Companion Theory Hypotheses  Unr Orth exact annihilators abccd1bc04c1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth exact annihilators abccd1bc04c1 construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth exact annihilators abccd1bc04c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L451-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L451-L476

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_dd.hex_8b.Thm_GlobalTheory_DualSide_exact_annihilators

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exact_annihilators_abccd1bc04c1 (n : ℕ) [NeZero n] {Q P : Type} [AddCommGroup Q] [Module (ZMod n) Q]
    [Finite Q] [AddCommGroup P] [Module (ZMod n) P] [Finite P]
    (B : Q →ₗ[ZMod n] P →ₗ[ZMod n] ZMod n) (hB : Function.Bijective B)
    (hB' : Function.Bijective B.flip) (U : Submodule (ZMod n) P) (V : Submodule (ZMod n) Q)
    (hUV : ∀ y ∈ V, ∀ x ∈ U, B y x = 0) (hcard : Nat.card U * Nat.card V = Nat.card P) :
    (∀ x, x ∈ U ↔ ∀ y ∈ V, B y x = 0) ∧ (∀ y, y ∈ V ↔ ∀ x ∈ U, B y x = 0) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«exact_annihilators» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exact_annihilators_abccd1bc04c1
