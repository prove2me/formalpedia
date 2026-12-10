-- Prove2me | Theorems.hex_c7.hex_63.Thm_GRHReadable_New_DescentPair_descentsVanish_of_hyperplaneSumsAnnihilate
-- name    : GRHReadable.New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:07:52.598164+00:00
-- url     : https://prove2.me/theorems/c763dbc9-e248-5b97-a4a1-e3bc9119f192
-- title:
--   GRHReadable.New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.Fock.GRHReadable.New.Gf.GRHReadable.New.Rows.GRHReadable.New.SiegelWeil.GRHReadable.New.Space.GRHReadable.New.stdLevel.GRHReadable.New.DescentPair`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.Valued _root_.GRHReadable.New.Space _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Gf _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Rows _root_.Filter`):
--
--   ```lean
--   theorem descentsVanish_of_hyperplaneSumsAnnihilate {y : O.FormV}
--       (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
--       (h_sums : O.HyperplaneSumsAnnihilate y)
--       (h_datum : ∀ P : MvPolynomial (InfinitePlace E × n × r) ℂ, BlockDescentVanishes u P y) :
--       DescentsVanish O.W (stdSpace E n) O.charW O.places.conjClosureᶜ
--         (star (algFormCoeff 1 u y.val))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.G`, `GRHReadable.New.Gf`, `GRHReadable.New.ResField`, `GRHReadable.New.U`, `GRHReadable.New.isIntegral_rat` and `GRHReadable.New.levelSpace` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.CMType`, `GRHReadable.New.stdSpace`, `GRHReadable.New.Space` and `GRHReadable.New.Space.embFin` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.WeylIndex` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.Set.conjClosure` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.WeilData` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.levelOf` and `GRHReadable.New.levelOf.reduction` (definitions bundle `GRHReadableT035` of this split); `GRHReadable.New.AlgForm`, `GRHReadable.New.SmoothForm`, `GRHReadable.New.algFormCoeff` and `GRHReadable.New.Space.weightRep` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.algFormRep` (definitions bundle `GRHReadableT092` of this split); `GRHReadable.New.LevelPlaces` and `GRHReadable.New.LevelPlaces.placeAt` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.DescentPair`, `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.charW`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair.residueLevelChar` and `GRHReadable.New.LevelPlaces.places` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.SiegelWeil.DescentsVanish` (definitions bundle `GRHReadableT143` of this split); `GRHReadable.New.DescentPair.BlockDescentVanishes` (definitions bundle `GRHReadableT154` of this split); `GRHReadable.New.DescentPair.HyperplaneSumsAnnihilate` (definitions bundle `GRHReadableT166` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Rows.descentsVanish_hyperbolicSum` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_cd.hex_a7.Def_GRHReadableT166

section

attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.Valued _root_.GRHReadable.New.Space _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Gf _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Rows _root_.Filter

namespace DescentPair

variable {E r n : Type} [Field E] [CMType E]

variable [DecidableEq n]

variable [Fintype n]

variable [Fintype r] [DecidableEq r] {O : DescentPair E r n}

variable [WeilData E] (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
  (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs)

variable [DecidableEq O.ChosenIndex]

theorem descentsVanish_of_hyperplaneSumsAnnihilate {y : O.FormV}
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y)
    (h_datum : ∀ P : MvPolynomial (InfinitePlace E × n × r) ℂ, BlockDescentVanishes u P y) :
    DescentsVanish O.W (stdSpace E n) O.charW O.places.conjClosureᶜ
      (star (algFormCoeff 1 u y.val)) := by
  sorry

end DescentPair

end New

end
end GRHReadable
end
