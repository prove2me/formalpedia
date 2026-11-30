-- Prove2me | Theorems.hex_ca.hex_16.Thm_GlobalTheory_ZV_GraphSystem_exists_product_system
-- name    : GlobalTheory.ZV.GraphSystem.exists_product_system
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:01.713748+00:00
-- url     : https://prove2.me/theorems/ca16ad2b-77bf-5697-8c4b-5a8b602fb8b6
-- title:
--   Graph System: exists product system
-- statement:
--   The Graph System construction uses the exists product system property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/MemSubringOfLocalInverse.lean#L263-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/MemSubringOfLocalInverse.lean#L263-L273

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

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
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.GraphSystem
open GlobalTheory.CechPic GlobalTheory.EndOnTorsion GlobalTheory.AmpleSpan
variable {X Y Z : Scheme.{0}}

theorem GlobalTheory.ZV.GraphSystem.exists_product_system : ∀ (K σ₁ σ₂ : Type) [Field K] [Finite σ₁] [Finite σ₂] (Y X₁ X₂ : Scheme.{0}) (s : Y ⟶ Sp K) (p₁ : X₁ ⟶ Sp K) (p₂ : X₂ ⟶ Sp K) (M₁ : LB X₁) (M₂ : LB X₂) (th₁ : σ₁ → M₁.Sec) (th₂ : σ₂ → M₂.Sec) (a₁ : Y ⟶ X₁) (a₂ : Y ⟶ X₂), M₁.IsLB → M₂.IsLB → VAmp p₁ M₁ th₁ → VAmp p₂ M₂ th₂ → IsClosedImmersion a₁ → a₁ ≫ p₁ = s → a₂ ≫ p₂ = s → ∃ (M : LB Y) (th : σ₁ × σ₂ → M.Sec), M.IsLB ∧ VAmp s M th ∧ LBIso (LB.div M (M₁.pull a₁)) (M₂.pull a₂) ∧ graphIdeal s M₁ th₁ a₁ M₂ th₂ a₂ = idealOf s M th (𝟙 Y) ∧ (∀ (R : Type) [CommRing R] (y : Sp R ⟶ Y) v₁ v₂, SecCoord M₁ th₁ (y ≫ a₁) v₁ → SecCoord M₂ th₂ (y ≫ a₂) v₂ → SecCoord M th y (fun i => v₁ i.1 * v₂ i.2)) ∧ ∀ i i' : σ₁ × σ₂, (∀ j, (th₁ i.1).f j = (th₁ i'.1).f j) → (∀ j, (th₂ i.2).f j = (th₂ i'.2).f j) → ∀ j, (th i).f j = (th i').f j := by sorry
