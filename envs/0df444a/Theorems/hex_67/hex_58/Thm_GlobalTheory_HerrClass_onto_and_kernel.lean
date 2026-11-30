-- Prove2me | Theorems.hex_67.hex_58.Thm_GlobalTheory_HerrClass_onto_and_kernel
-- name    : GlobalTheory.HerrClass.onto_and_kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:45:40.507153+00:00
-- url     : https://prove2.me/theorems/6758ef62-7629-5716-9d9e-b961e5315abe
-- title:
--   Herr Class: onto and kernel
-- statement:
--   The Herr Class construction uses the onto and kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceLocalLatticeRepresentationSpace.lean#L235-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceLocalLatticeRepresentationSpace.lean#L235-L353

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {S : Sit}

theorem GlobalTheory.HerrClass.onto_and_kernel (E : S.Comparison₂) (hmul : ∀ g h x, S.gR (g * h) x = S.gR g (S.gR h x))
    (hφ : ∀ g x, S.φR (S.gR g x) = S.gR g (S.φR x))
    (hinj : Function.Injective (algebraMap S.O S.RW)) (hF : FNatW S) (hD : DecW S E)
    (T : LocLat S.G S.Qp S.LL S.O) [T2Space T.V] {G' : Type} [Group G'] [TopologicalSpace G']
    (ι : G' →* S.G) (κ : ↥(Hker S) →* G') (hκ : Continuous κ) (hικ : ∀ h, ι (κ h) = (h : S.G))
    (hι : Function.Injective ι)
    (ρ' : Representation S.LL G' T.V) (hρ : ∀ g x, ρ' g x = T.ρ (ι g) x)
    (L' : Lattice (O := S.O) ρ') (hL : L'.T = T.L.T)
    (Δ : Finset S.W.Gam) (h1Δ : (1 : S.W.Gam) ∈ Δ) (hΔm : ∀ x ∈ Δ, ∀ y ∈ Δ, x * y ∈ Δ)
    (hΔi : ∀ x ∈ Δ, x⁻¹ ∈ Δ) (hl : ∀ δ ∈ Δ, ∃ g, S.W.resΓ (ι g) = δ)
    (hu : IsUnit (Δ.card : S.O)) (γ : S.W.Gam) (hγ : ∃ g, S.W.resΓ (ι g) = γ)
    (hden : ∀ U : Subgroup G', IsClosed (U : Set G') →
      (∀ g, (S.W.resΓ (ι g) ∈ Δ ∨ S.W.resΓ (ι g) = γ) → g ∈ U) → ∀ g, g ∈ U)
    (Z : Submodule S.O (S.W.DD T × S.W.DD T))
    (hZ : ∀ y z, S.W.γD T γ y - y = S.W.φD T z - z →
      (∀ δ ∈ Δ, S.W.γD T δ y = y ∧ S.W.γD T δ z = z) → (y, z) ∈ Z)
    (cl : ↥Z →ₗ[S.O] LatticeCohomology L')
    (hcl : ∀ (pr : ↥Z) (b : TW S.RW T),
      TWmap S.φR T b - b = E.jD T (pr : S.W.DD T × S.W.DD T).1 →
      ∃ c : ↥(latticeCocycles L'), Submodule.Quotient.mk c = cl pr ∧
        ∀ (g : G') (t : ↥T.L.T), (t : T.V) = (c : G' → T.V) g →
          (S.W.resΓ (ι g) ∈ Δ → (1 : S.RW) ⊗ₜ[S.O] t = -(TWact (S.gR (ι g)) T (ι g) b - b)) ∧
          (S.W.resΓ (ι g) = γ → (1 : S.RW) ⊗ₜ[S.O] t =
            E.jD T (pr : S.W.DD T × S.W.DD T).2 - (TWact (S.gR (ι g)) T (ι g) b - b))) :
    Function.Surjective cl ∧ ∀ pr : ↥Z, cl pr = 0 ↔ ∃ m, (∀ δ ∈ Δ, S.W.γD T δ m = m) ∧
      (pr : S.W.DD T × S.W.DD T) = (S.W.φD T m - m, S.W.γD T γ m - m) := by sorry
