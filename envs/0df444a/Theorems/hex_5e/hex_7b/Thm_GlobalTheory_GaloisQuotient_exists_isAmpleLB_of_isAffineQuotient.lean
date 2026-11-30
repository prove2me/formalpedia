-- Prove2me | Theorems.hex_5e.hex_7b.Thm_GlobalTheory_GaloisQuotient_exists_isAmpleLB_of_isAffineQuotient
-- name    : GlobalTheory.GaloisQuotient.exists_isAmpleLB_of_isAffineQuotient
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:41:15.373062+00:00
-- url     : https://prove2.me/theorems/5e7b30b7-9166-5971-9ad8-5c96897a0df1
-- title:
--   Galois Quotient: exists is Ample LB of is Affine Quotient
-- statement:
--   The Galois Quotient construction uses the exists is Ample LB of is Affine Quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsQProjOverTargetOfIsGaloisCover.lean#L201-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsQProjOverTargetOfIsGaloisCover.lean#L201-L225

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAffineCoverOfQuotient
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverTargetOfIsGaloisCover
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
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.GaloisQuotient
open TopologicalSpace

theorem GlobalTheory.GaloisQuotient.exists_isAmpleLB_of_isAffineQuotient {Γ : Type} [Group Γ] [Finite Γ] {R : Type} [CommRing R]
    {X Y : Scheme.{0}} {s : X ⟶ Sp R} {ρ : Γ →* Aut X} {π : X ⟶ Y} (hq : IsAffineQuotient ρ π)
    (h : IsQProjOver s) : ∃ L : LB Y, IsAmpleLB L := by sorry
