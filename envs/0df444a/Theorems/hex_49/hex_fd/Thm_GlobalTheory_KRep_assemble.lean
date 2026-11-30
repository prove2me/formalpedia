-- Prove2me | Theorems.hex_49.hex_fd.Thm_GlobalTheory_KRep_assemble
-- name    : GlobalTheory.KRep.assemble
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:24:35.23229+00:00
-- url     : https://prove2.me/theorems/49fdc283-63ff-4dbb-a89a-7f1191889d75
-- title:
--   KRep: assemble
-- statement:
--   The KRep construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionLeftExactFunctorKernelSquareMatrix.lean#L110-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionLeftExactFunctorKernelSquareMatrix.lean#L110-L240

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeneratorsOfCardHomResidueFieldLeStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatibleGeneratorsTowerLocalRingStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChainLeIInfSupPowSmulTopOfPrecompleteStatement
import Definitions.hex_a9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTorsionModuleExtendingResidueMapsStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftExactFunctorRepresentableTorsionModulesStatement
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionLeftExactFunctorKernelSquareMatrix
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing CategoryTheory GlobalTheory.SelFun Formalism.MainNotions.BlochKatoReduction
open GlobalTheory GlobalTheory.KRep
variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

theorem GlobalTheory.KRep.assemble [IsNoetherianRing Λ] [Finite (ResidueField Λ)] (F : ModuleCat.{0} Λ ⥤ ModuleCat.{0} Λ) [F.Additive]
    [F.Linear Λ]
    (hcol : ∀ B : ModuleCat.{0} Λ, Tors Λ B → ∀ y : F.obj B, ∃ B' : Submodule Λ B, B'.FG ∧
      y ∈ LinearMap.range (F.map (ModuleCat.ofHom B'.subtype)).hom)
    (M : ℕ → ModuleCat.{0} Λ) (ξ : ∀ n, F.obj (M n)) (t : ∀ n, M (n + 1) ⟶ M n)
    (ht : ∀ n, (F.map (t n)).hom (ξ (n + 1)) = ξ n)
    (hmin : ∀ n, ∀ B : ModuleCat.{0} Λ, Tors Λ B → ∀ φ : M n ⟶ B, (F.map φ).hom (ξ n) = 0 → φ = 0)
    (huniv : ∀ n, ∀ B : ModuleCat.{0} Λ, Finite B → (∀ x ∈ maximalIdeal Λ ^ (n + 1), ∀ y : B, x • y = 0) →
      ∀ η : F.obj B, ∃ φ : M n ⟶ B, (F.map φ).hom (ξ n) = η)
    {a : ℕ} (p : ∀ n, (Fin a → Λ) →ₗ[Λ] M n) (hp : ∀ n, Function.Surjective (p n))
    (hpt : ∀ n c, (t n).hom (p (n + 1) c) = p n c) (N : Submodule Λ (Fin a → Λ)) (hN : ∀ n, N ≤ LinearMap.ker (p n))
    (hN' : ∀ n, LinearMap.ker (p n) ≤ N ⊔ maximalIdeal Λ ^ (n + 1) • ⊤) :
    ∃ e : ∀ B : ModuleCat.{0} Λ, Tors Λ B → (↥(sol N B) ≃ₗ[Λ] F.obj B),
      ∀ (B B' : ModuleCat.{0} Λ) (hB : Tors Λ B) (hB' : Tors Λ B') (f : B ⟶ B') (x : sol N B) (x' : sol N B'),
        (∀ c, x'.1 c = f.hom (x.1 c)) → e B' hB' x' = (F.map f).hom (e B hB x) := by sorry
