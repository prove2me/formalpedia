-- Prove2me | Theorems.hex_4c.hex_9f.Thm_GlobalTheory_AbHomDesc_exists_baseChange_subring
-- name    : GlobalTheory.AbHomDesc.exists_baseChange_subring
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:33:17.2897+00:00
-- url     : https://prove2.me/theorems/4c9fd644-d865-5c8b-84fd-1c62c8c0528c
-- title:
--   Ab Hom Desc: exists base Change subring
-- statement:
--   The Ab Hom Desc construction uses the exists base Change subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianHomReductionDescendsFinitelyGenerated.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianHomReductionDescendsFinitelyGenerated.lean#L26-L35

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_fa.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IotaCompTrans
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteTypeSubringAdjoin
import Definitions.hex_4f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MorphismDescendsToSubring
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableExtensionMultiplesOfSemistable
import Definitions.hex_ab.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmoothOfRelDimOfIsUnitProperFlat
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_da.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullbackFactor
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHomReductionDescendsFinitelyGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AbHomDesc

theorem GlobalTheory.AbHomDesc.exists_baseChange_subring : ∀ (R : Type) [CommRing R] (S S' : Subring R) (h : S ≤ S') (g : ℕ) (A : Over (Sp R)) [GrpObj A] (AS : Over (Sp S)) [GrpObj AS] (φ : A.left ⟶ AS.left), IsAbelianScheme AS → SmoothOfRelativeDimension g AS.hom → IsGrpPullback A AS (spMap S.subtype) φ → ∃ (AS' : Over (Sp S')) (_ : GrpObj AS') (φ' : A.left ⟶ AS'.left) (ρ : AS'.left ⟶ AS.left), IsAbelianScheme AS' ∧ SmoothOfRelativeDimension g AS'.hom ∧ IsGrpPullback A AS' (spMap S'.subtype) φ' ∧ IsGrpPullback AS' AS (spMap (Subring.inclusion h)) ρ ∧ φ' ≫ ρ = φ := by sorry
