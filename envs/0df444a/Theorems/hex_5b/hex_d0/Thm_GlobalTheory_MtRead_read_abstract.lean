-- Prove2me | Theorems.hex_5b.hex_d0.Thm_GlobalTheory_MtRead_read_abstract
-- name    : GlobalTheory.MtRead.read_abstract
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:48:10.597796+00:00
-- url     : https://prove2.me/theorems/5bd0d769-d13e-544d-82e6-7570916b5f9e
-- title:
--   Mt Read: read abstract
-- statement:
--   The Mt Read construction uses the read abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleTwistOfTwistingCharacter.lean#L72-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleTwistOfTwistingCharacter.lean#L72-L150

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK)
open Formalism.AUTREP (GAf)
open GlobalTheory.FormInner (frameEquiv)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.MtRead
variable {D : D7}
variable {S T : HSp D} {n : ℕ}

theorem GlobalTheory.MtRead.read_abstract {G G' Γ' R W P I V : Type} [Group G] [Group G'] [Group Γ'] [CommRing R] [IsDomain R] [AddCommGroup W]
    [Module (FractionRing R) W] [AddCommGroup P] [Module ℂ P] [Finite I] [AddCommGroup V] [Module (FractionRing R) V]
    (φ : G ≃* G') (Γ J : Subgroup G) (J' : Subgroup G') (ι : Γ' → G') (e : FractionRing R →+* ℂ) (ρ : Γ → W → W) (χ : J → FractionRing R)
    (act : Γ' → P → P) (lam : J' → ℂ) (ω : W →ₛₗ[e] P) (val : Set P)
    (L : G' → Submodule (e.comp (algebraMap R (FractionRing R))).range P)
    (A : Submodule (FractionRing R) (G → W))
    (hA : ∀ f, f ∈ A ↔ (∀ (γ : Γ) g, f (γ * g) = ρ γ (f g)) ∧ ∀ (κ : J) g, f (g * κ) = χ κ • f g)
    (M : Set (G' → P))
    (hM : ∀ F, F ∈ M ↔ ((∀ h, F h ∈ val) ∧ ∀ γ h (k : J'), F (ι γ * h * k) = lam k • act γ (F h)) ∧ ∀ h, F h ∈ L h)
    (h1 : ∃ γ, ι γ = 1 ∧ ∀ x, act γ x = x) (hl1 : lam 1 = 1)
    (hr1 : ∀ γ : Γ, ∃ γ', ι γ' = φ γ) (hr2 : ∀ γ', ∃ γ : Γ, ι γ' = φ γ)
    (hinj : Function.Injective ω) (hval : ∀ w, ω w ∈ val) (heq : ∀ (γ : Γ) γ', ι γ' = φ γ → ∀ w, ω (ρ γ w) = act γ' (ω w))
    (hrange : ∀ h, ∀ x ∈ L h, x ∈ Set.range ω) (hden : ∀ h w, ∃ c : R, c ≠ 0 ∧ ω (algebraMap R (FractionRing R) c • w) ∈ L h)
    (hJ1 : ∀ g, g ∈ J ↔ φ g ∈ J') (hJ2 : ∀ g (h : g ∈ J) (h' : φ g ∈ J'), e (χ ⟨g, h⟩) = lam ⟨φ g, h'⟩)
    (hlam : ∀ k, lam k ∈ (e.comp (algebraMap R (FractionRing R))).range)
    (hact : ∀ γ h (k : J'), ∀ x ∈ L h, act γ x ∈ L (ι γ * h * k))
    (y : I → G') (hy : ∀ h, ∃ i γ, ∃ k : J', h = ι γ * y i * k) (real : V ≃ₗ[FractionRing R] A) :
    ∃ r : V →ₛₗ[e] (G' → P), Function.Injective r ∧ (∀ F ∈ M, F ∈ Set.range r) ∧
      Submodule.span (FractionRing R) {f | r f ∈ M} = ⊤ ∧ ∀ f g, r f (φ g) = ω ((real f).1 g) := by sorry
