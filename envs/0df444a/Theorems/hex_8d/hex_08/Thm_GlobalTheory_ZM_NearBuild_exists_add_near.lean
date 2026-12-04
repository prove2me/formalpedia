-- Prove2me | Theorems.hex_8d.hex_08.Thm_GlobalTheory_ZM_NearBuild_exists_add_near
-- name    : GlobalTheory.ZM.NearBuild.exists_add_near
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:36.596251+00:00
-- url     : https://prove2.me/theorems/8d08713f-f3a5-5a27-ac03-5a5f6a9cdf4f
-- title:
--   Near Build: exists add near
-- statement:
--   The Near Build construction uses the exists add near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAdditionMorphismThetaFamilyNearGoodPrime.lean#L22-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAdditionMorphismThetaFamilyNearGoodPrime.lean#L22-L128

import Mathlib
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseOfDenseP
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_69.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyAdditionMorphismThetaLevel
import Definitions.hex_d2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyHomOfGraphsOverRingInvertingElementStatement
import Definitions.hex_78.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdditionGraphThetaObjectCutOutBoundedDegree
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAdditionMorphismThetaFamilyNearGoodPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZM.NearBuild
open GlobalTheory.ZM.BuildAdd
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.NearBuild

theorem GlobalTheory.ZM.NearBuild.exists_add_near : Out.Laws → Out.Laws2 → ∀ (g : ℕ) (J : Type) [Finite J] (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ n : ℕ), n.Prime → Odd n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (o : Type) [CommRing o] (b : TBase o ((n ^ j) ^ 2)) (R : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] (β : o →+* R) (v : Ix g ((n ^ j) ^ 2) → R) (Z : Over (Sp R)) (M : LB Z.left) (th : Ix g ((n ^ j) ^ 2) → M.Sec) (sc : Ix g ((n ^ j) ^ 2) → (Out.baseOver (Sp R) ⟶ Z)) (q₀ : Ideal R), Den b Mat κ β v q₀ → Fam b Mat κ β v (n ^ 2) M th sc → Smooth Z.hom → ∃ f : R, f ∉ q₀ ∧ ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), IsUnit (ρ f) → ∀ (Z' : Over (Sp R')) (π : Z'.left ⟶ Z.left), IsPullback π Z'.hom Z.hom (spMap ρ) → ∃ mu : Z' ⊗ Z' ⟶ Z', AddOk b Mat κ β v (n ^ 2) M th sc ρ π mu := by sorry
