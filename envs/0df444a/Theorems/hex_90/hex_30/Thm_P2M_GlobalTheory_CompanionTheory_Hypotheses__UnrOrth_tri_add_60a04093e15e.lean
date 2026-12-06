-- Prove2me | Theorems.hex_90.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_tri_add_60a04093e15e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_tri_add_60a04093e15e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:02:57.133527+00:00
-- url     : https://prove2.me/theorems/903027b5-c720-5908-8ea3-7262627d01aa
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth tri add 60a04093e15e: P2 M Global Theory Companion Theory Hypotheses  Unr Orth tri add 60a04093e15e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth tri add 60a04093e15e construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth tri add 60a04093e15e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L335-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L335-L352

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo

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
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M₁ M₂ P : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup P] [Module R P]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_tri_add_60a04093e15e (f₁ : Module.End R M₁) (f₂ : Module.End R M₂) (fP : Module.End R P)
    (b : M₁ →ₗ[R] M₂ →ₗ[R] P) (hb : ∀ x y, b (f₁ x) (f₂ y) = fP (b x y)) (m₁ : M₁) (m₂ : M₂)
    (a c : ℕ) :
    tri f₁ f₂ b m₁ m₂ (a + c) = tri f₁ f₂ b m₁ m₂ a + (fP ^ a) (tri f₁ f₂ b m₁ m₂ c) +
      b (geo f₁ m₁ a) ((f₂ ^ a) (geo f₂ m₂ c)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«tri_add» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_tri_add_60a04093e15e
