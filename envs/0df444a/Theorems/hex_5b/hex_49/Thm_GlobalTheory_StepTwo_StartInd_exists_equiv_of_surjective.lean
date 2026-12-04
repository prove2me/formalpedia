-- Prove2me | Theorems.hex_5b.hex_49.Thm_GlobalTheory_StepTwo_StartInd_exists_equiv_of_surjective
-- name    : GlobalTheory.StepTwo.StartInd.exists_equiv_of_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:45:25.700381+00:00
-- url     : https://prove2.me/theorems/5b495402-0df3-5ff1-8e29-1a9cff8eb684
-- title:
--   Start Ind: exists equiv of surjective
-- statement:
--   The Start Ind construction uses the exists equiv of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCocycleChangeScalarsBack.lean#L123-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCocycleChangeScalarsBack.lean#L123-L144

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleChangeScalarsBack
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.StepTwo GlobalTheory.StepTwo.StartInd

theorem GlobalTheory.StepTwo.StartInd.exists_equiv_of_surjective {Λ Λ' V W W' : Type} [CommRing Λ] [CommRing Λ'] [AddCommGroup V] [Module Λ V] [Module Λ' V]
    [AddCommGroup W] [Module Λ W] [AddCommGroup W'] [Module Λ' W'] (π : Λ →+* Λ') (hπ : Function.Surjective π)
    (hs : ∀ (a : Λ) (m : V), a • m = π a • m) (K : Submodule Λ V) (K' : Submodule Λ' V) (hK : ∀ x, x ∈ K' ↔ x ∈ K)
    (S : Submodule Λ W) (S' : Submodule Λ' W') (f : W →ₛₗ[π] W') (hf : Function.Bijective f) (hS : ∀ x, f x ∈ S' ↔ x ∈ S)
    (e : K ≃ₗ[Λ] S) : ∃ e' : K' ≃ₗ[Λ'] S', ∀ x : K', (e' x).1 = f (e ⟨x.1, (hK _).1 x.2⟩).1 := by sorry
