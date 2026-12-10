-- Prove2me | Theorems.hex_cb.hex_1f.Thm_GRHReadable_New_Selmer_isRepOfType_normalisedRep
-- name    : GRHReadable.New.Selmer.isRepOfType_normalisedRep
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:12:43.188085+00:00
-- url     : https://prove2.me/theorems/cb1fe175-7078-5dd8-b2eb-b41e4a14a1f8
-- title:
--   GRHReadable.New.Selmer.isRepOfType_normalisedRep: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Matrix.GRHReadable.New.Gf.GRHReadable.New.Patching.GRHReadable.New.Space.GRHReadable.New.stdLevel.GRHReadable.Polynomial.GRHReadable.Representation.GRHReadable.Set.GRHReadable.Subgroup.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.GRHReadable.New.Patching _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Representation _root_.Representation _root_.MonoidAlgebra _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLevel _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Space`):
--
--   ```lean
--   lemma isRepOfType_normalisedRep [Nonempty n] {ϑ : D.Twist}
--       {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
--       {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} {H : FinPlace D.E → ℂ[X]}
--         {R : GalRep ℓ D.E n}
--       (h_eig : IsEigenform f.val H) (h_att : GaloisRep.Attached H R) {S : Set (FinPlace D.E)}
--       (h_sph : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D),
--         v ∉ (range O.chosenPlace).conjClosure →
--           f.val ∈ sphericalAt (rightRegular ℂ (Gf D.E n) (WeylIndex n O.columnCount → ℂ)) v)
--       {s : ℕ} {t : Fin s → ℕ} (h_lab : ∀ i : O.ChosenIndex,
--         HasProductLabel f.val (O.isConjApart_chosenPlace.star_ne i i)
--           (faithfulChar (ResField (O.chosenPlace i))) (Fintype.card r) (scaledTypePoly O c i) 1 t) :
--       IsRepOfType O O.rankDiff (normalisedJumps O)
--         (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff) S
--         (normalisedRep O R)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.Gf`, `GRHReadable.New.ResField`, `GRHReadable.New.ThePrime`, `GRHReadable.New.instFiniteResField` and `GRHReadable.New.rightRegular` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.stdSpace` and `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.WeylIndex` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.Set.conjClosure` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.IsConjApart` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.faithfulChar` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.faithfulChar_injective` (definitions bundle `GRHReadableT043` of this split); `GRHReadable.New.placesDividing` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.sphericalAt` (definitions bundle `GRHReadableT064` of this split); `GRHReadable.New.GalRep` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Space.forms` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.IsEigenform` (definitions bundle `GRHReadableT083` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.GaloisRep.Attached` (definitions bundle `GRHReadableT116` of this split); `GRHReadable.New.HasProductLabel` (definitions bundle `GRHReadableT124` of this split); `GRHReadable.New.Data` and `GRHReadable.New.Data.E` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.columnCount` and `GRHReadable.New.DescentPair.detExp` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.LevelPlaces.isConjApart_chosenPlace` (definitions bundle `GRHReadableT128` of this split); `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.DescentPair.rankDiff` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` and `GRHReadable.New.Selmer.placesAboveM` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Selmer.IsLiftSetting`, `GRHReadable.New.Selmer.IsRepOfType`, `GRHReadable.New.Selmer.normalisedJumps`, `GRHReadable.New.Selmer.normalisedRep` and `GRHReadable.New.Selmer.scaledTypePoly` (definitions bundle `GRHReadableT176` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.IsFormOfType.isRepOfType_normalisedRep` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Representation end GRHReadable.Representation
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Selmer

open _root_.GRHReadable.New.Patching _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Representation _root_.Representation _root_.MonoidAlgebra _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLevel _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Space

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section

variable {O : DescentPair D.E r n} [DecidableEq n]

lemma isRepOfType_normalisedRep [Nonempty n] {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} {H : FinPlace D.E → ℂ[X]}
      {R : GalRep ℓ D.E n}
    (h_eig : IsEigenform f.val H) (h_att : GaloisRep.Attached H R) {S : Set (FinPlace D.E)}
    (h_sph : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D),
      v ∉ (range O.chosenPlace).conjClosure →
        f.val ∈ sphericalAt (rightRegular ℂ (Gf D.E n) (WeylIndex n O.columnCount → ℂ)) v)
    {s : ℕ} {t : Fin s → ℕ} (h_lab : ∀ i : O.ChosenIndex,
      HasProductLabel f.val (O.isConjApart_chosenPlace.star_ne i i)
        (faithfulChar (ResField (O.chosenPlace i))) (Fintype.card r) (scaledTypePoly O c i) 1 t) :
    IsRepOfType O O.rankDiff (normalisedJumps O)
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff) S
      (normalisedRep O R) := by
  sorry

end

end New.Selmer
end GRHReadable
end
