-- Prove2me | Theorems.hex_5e.hex_4b.Thm_GlobalTheory_ZM_SiegPull_lev_comm_of_basis
-- name    : GlobalTheory.ZM.SiegPull.lev_comm_of_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:30:06.700404+00:00
-- url     : https://prove2.me/theorems/5e4b9215-9f58-54da-969b-4963043bcf09
-- title:
--   Sieg Pull: lev comm of basis
-- statement:
--   The Sieg Pull construction uses the lev comm of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SiegelStructurePullback.lean#L136-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SiegelStructurePullback.lean#L136-L168

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_58.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.SiegPull
variable {S S' : Scheme.{0}} {f : S' ⟶ S}

theorem GlobalTheory.ZM.SiegPull.lev_comm_of_basis {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G']
    {χ : G'.left ⟶ G.left} (h : IsGrpPullback G' G f χ) {n : ℕ} {M : Type} [AddCommGroup M] (e : (Fin n → ℤ) ≃ₗ[ℤ] M)
    (l : M → (𝟙_ (Over S) ⟶ G)) (l' : M → (𝟙_ (Over S') ⟶ G')) (hl : ∀ a b, l (a + b) = l a * l b)
    (hl' : ∀ a b, l' (a + b) = l' a * l' b)
    (H : ∀ i, (l' (e (Pi.single i 1))).left ≫ χ = f ≫ (l (e (Pi.single i 1))).left) (a : M) :
    (l' a).left ≫ χ = f ≫ (l a).left := by sorry
