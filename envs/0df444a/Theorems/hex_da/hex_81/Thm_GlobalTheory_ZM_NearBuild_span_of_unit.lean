-- Prove2me | Theorems.hex_da.hex_81.Thm_GlobalTheory_ZM_NearBuild_span_of_unit
-- name    : GlobalTheory.ZM.NearBuild.span_of_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:54:18.024421+00:00
-- url     : https://prove2.me/theorems/da814821-7c06-51e8-9117-fa987985df97
-- title:
--   Near Build: span of unit
-- statement:
--   The Near Build construction uses the span of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsThetaObjectNearGoodPrime.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsThetaObjectNearGoodPrime.lean#L48-L50

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAdditionMorphismThetaFamilyNearGoodPrimeStatement
import Definitions.hex_7f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEndomorphismsExtendNearGoodPrimeStatement
import Definitions.hex_22.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocLoc
import Definitions.hex_77.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ChartPullCompOfPullPull
import Definitions.hex_3a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionsFam
import Definitions.hex_14.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGoodThetaObjectEmbeddingDataStatement
import Definitions.hex_f6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GrpFamOfDenseFibres
import Definitions.hex_8d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KTrivNearGoodPrime
import Definitions.hex_00.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwayFlatProjRep
import Definitions.hex_49.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NearCOfPolFamOfKTriv
import Definitions.hex_68.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPolFamOfGrpFam
import Definitions.hex_e2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolFamBaseChange
import Definitions.hex_ac.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRep
import Definitions.hex_bf.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsOpensSmoothOfRelativeDimensionOfFlat
import Definitions.hex_e1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGeometricallyConnectedAwayOfFibre
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseOfDenseP
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_88.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectNearGoodPrime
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
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.NearBuild
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)}
  {Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} {κ : ℕ} {R : Type} [CommRing R] {β : o →+* R} {v : Ix g (N' ^ 2) → R}

theorem GlobalTheory.ZM.NearBuild.span_of_unit {R' I : Type} [CommRing R'] {w : I → R'} (a : I) (h : IsUnit (w a)) :
    Ideal.span (Set.range w) = ⊤ := by sorry
