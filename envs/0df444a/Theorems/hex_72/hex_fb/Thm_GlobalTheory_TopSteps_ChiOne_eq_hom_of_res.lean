-- Prove2me | Theorems.hex_72.hex_fb.Thm_GlobalTheory_TopSteps_ChiOne_eq_hom_of_res
-- name    : GlobalTheory.TopSteps.ChiOne.eq_hom_of_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:43:09.236576+00:00
-- url     : https://prove2.me/theorems/72fb0442-3218-5a1e-8d6c-4e4177274608
-- title:
--   Chi One: eq hom of res
-- statement:
--   The Chi One construction uses the eq hom of res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClsEqHomModInertia.lean#L146-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClsEqHomModInertia.lean#L146-L252

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZlStatement
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
variable {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']

theorem GlobalTheory.TopSteps.ChiOne.eq_hom_of_res {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O] [IsLocalRing O]
    (hm : IsLocalRing.maximalIdeal O = Ideal.span {Γ.lam}) [Finite (resK Γ)]
    (I : Subgroup G) (F : G) (ν : G →* Multiplicative ℤ_[l]) (hν : Continuous ν) (hI : ∀ σ ∈ I, ν σ = 1)
    (hF : ν F = Multiplicative.ofAdd 1)
    (A : ∀ (X : Type) [AddCommGroup X] [Module O X], Set (H1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤))
    (hsub : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X],
      ∃ B : Submodule O (H1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤), A X = B)
    (hmap : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X]
      (X' : Type) [AddCommGroup X'] [Module O X'] [Finite X'] (f : X →ₗ[O] X')
      (c : H1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤),
      (c ∈ A X → coefH1 (Γ.Wchi 1) Γ.χ₁ f c ∈ A X') ∧
      (Function.Injective f → coefH1 (Γ.Wchi 1) Γ.χ₁ f c ∈ A X' → c ∈ A X))
    (hres : ∀ (s : ℕ) (c : Fin s → H1 (twCoef (Γ.Wchi 1) Γ.χ₁ (resK Γ)) ⊤), (∀ a, c a ∈ A (resK Γ)) →
      IndepMod Γ.lam c → s ≤ 1)
    (hunr : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], homModInertia Γ X I ⊆ A X)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] : A X = homModInertia Γ X I := by sorry
