-- Prove2me | Theorems.hex_58.hex_3d.Thm_GlobalTheory_CM_FamCompare_exists_complexStructure
-- name    : GlobalTheory.CM.FamCompare.exists_complexStructure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:21:22.608972+00:00
-- url     : https://prove2.me/theorems/583d639b-b778-5bf7-87d0-59e49071f3bd
-- title:
--   Fam Compare: exists complex Structure
-- statement:
--   The Fam Compare construction uses the exists complex Structure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PrincipalRootReZeroImSq.lean#L384-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PrincipalRootReZeroImSq.lean#L384-L424

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
import Theorems.hex_0d.hex_04.Thm_GlobalTheory_PrincipalDatum_exists_complexStructure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open scoped TensorProduct

theorem GlobalTheory.CM.FamCompare.exists_complexStructure {V : Type} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (halt : ∀ x y, B x y = -B y x) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (R : V →ₗ[ℝ] V) {t : ℝ} (ht : t ≠ 0)
    (hR : ∀ x, R (R x) = -(t ^ 2) • x) (hB : ∀ x y, B (R x) y = -B x (R y)) {W₁ W₂ : Submodule ℝ V}
    (hs : W₁ ⊔ W₂ = ⊤) (ho : ∀ x ∈ W₁, ∀ y ∈ W₂, B x y = 0) (s₁ : ∀ x ∈ W₁, R x ∈ W₁) (s₂ : ∀ x ∈ W₂, R x ∈ W₂)
    (p₁ : ∀ x ∈ W₁, 0 ≤ t * B (R x) x) (p₂ : ∀ x ∈ W₂, 0 ≤ -t * B (R x) x) :
    ∃ J : V →ₗ[ℝ] V, (∀ x ∈ W₁, J x = t⁻¹ • R x) ∧ (∀ x ∈ W₂, J x = -t⁻¹ • R x) ∧ (∀ x, J (J x) = -x) ∧
      (∀ x y, B (J x) (J y) = B x y) ∧ ∀ x, x ≠ 0 → 0 < B (J x) x := by sorry
