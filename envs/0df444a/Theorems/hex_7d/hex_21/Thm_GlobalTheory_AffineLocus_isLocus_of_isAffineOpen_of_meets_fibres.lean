-- Prove2me | Theorems.hex_7d.hex_21.Thm_GlobalTheory_AffineLocus_isLocus_of_isAffineOpen_of_meets_fibres
-- name    : GlobalTheory.AffineLocus.isLocus_of_isAffineOpen_of_meets_fibres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:31:56.744258+00:00
-- url     : https://prove2.me/theorems/7d21a613-f0c0-588c-91d6-14d910a56594
-- title:
--   Affine Locus: is Locus of is Affine Open of meets fibres
-- statement:
--   The Affine Locus construction uses the is Locus of is Affine Open of meets fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenMeetingFibresIsNonvanishingLocus.lean#L20-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenMeetingFibresIsNonvanishingLocus.lean#L20-L45

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_95.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPreimageSupOfStalkKrullDimLeOneFlatStatement
import Definitions.hex_45.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingLocusExtendFromBigOpenStatement
import Definitions.hex_2b.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoSmulPicardClassExtendsAbelianSchemeStatement
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingLocusPullbackAndVanishIntoLocusStatement
import Definitions.hex_87.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierLocusOverDenseOpenBaseStatement
import Definitions.hex_c6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenMeetingFibresIsNonvanishingLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.EndOnTorsion
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AffineLocus

theorem GlobalTheory.AffineLocus.isLocus_of_isAffineOpen_of_meets_fibres : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ V : A.left.Opens, IsAffineOpen V → (∀ s : Sp R, ∃ x ∈ V, A.hom x = s) → ∃ c : Pic A.left, IsLocus c V := by sorry
