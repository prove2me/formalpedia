-- Prove2me | Theorems.hex_b3.hex_36.Thm_GlobalTheory_NewPrime_ScalarChange_tr_injective
-- name    : GlobalTheory.NewPrime.ScalarChange.tr_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:02:08.396259+00:00
-- url     : https://prove2.me/theorems/b336abfb-2f1f-58e5-a685-538bf44a322a
-- title:
--   Scalar Change: tr injective
-- statement:
--   The Scalar Change construction uses the tr injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerCocyclesScalarChangeTransfer.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerCocyclesScalarChangeTransfer.lean#L35-L45

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_72.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerCocyclesScalarChangeTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory.ResSel.CoefMap
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.ScalarChange
variable {R R' : Type} [CommRing R] [CommRing R'] (σ : R →+* R') {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {M : Type} [AddCommGroup M] [Module R M] [Module R' M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M] [ContinuousConstSMul R' M]
  (hs : ∀ (a : R) (m : M), a • m = σ a • m)
  (rho : Representation R Γ M) (rho' : Representation R' Γ M) (he : ∀ g m, rho g m = rho' g m)

theorem GlobalTheory.NewPrime.ScalarChange.tr_injective : Function.Injective (tr σ hs rho rho' he) := by sorry
