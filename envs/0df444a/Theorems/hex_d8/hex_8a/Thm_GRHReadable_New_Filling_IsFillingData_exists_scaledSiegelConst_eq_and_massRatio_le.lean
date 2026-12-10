-- Prove2me | Theorems.hex_d8.hex_8a.Thm_GRHReadable_New_Filling_IsFillingData_exists_scaledSiegelConst_eq_and_massRatio_le
-- name    : GRHReadable.New.Filling.IsFillingData.exists_scaledSiegelConst_eq_and_massRatio_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:53:28.225728+00:00
-- url     : https://prove2.me/theorems/d88a6180-fc07-50b2-b333-8dd189a12686
-- title:
--   GRHReadable.New.Filling.IsFillingData.exists_scaledSiegelConst_eq_and_massRatio_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.NNReal.GRHReadable.New.CoordChange.GRHReadable.New.Floors.GRHReadable.New.Floors.FloorGroups.GRHReadable.New.Floors.IntegralPlace.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.GRHReadable.Set.GRHReadable.New.Filling`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.GRHReadable.NNReal _root_.NNReal _root_.Fintype _root_.Filter _root_.Topology _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.OpenAddSubgroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Complex _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData _root_.ComplexOrder`):
--
--   ```lean
--   lemma IsFillingData.exists_scaledSiegelConst_eq_and_massRatio_le
--       [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] [P : IntegralPlace (LocProd T)]
--       {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
--         5)}
--       (hF : S.IsFillingData T F) (Z : F.IntermediateGroup) :
--       ∃ D : ℝ,
--         0 < D ∧
--         S.scaledSiegelConst = D * Fintype.card S.Classes * S.siegelConst ∧
--         Z.massRatio ≤ F.measureH F.congruenceSubgroup *
--           (F.groupMeasure F.congruenceSubgroup ^ 2 * Fintype.card Z.Cosets) * ENNReal.ofReal D
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.LocField`, `GRHReadable.New.U`, `GRHReadable.New.instMeasurableSpaceMatrix_solutions`, `GRHReadable.New.instMeasureSpaceLocField` and `GRHReadable.New.𝔸f` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape`, `GRHReadable.New.Shape.BesselIndex`, `GRHReadable.New.Shape.MiddleIndex` and `GRHReadable.New.Shape.Form.splitGram` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.CMType` and `GRHReadable.New.Shape.Form.G` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Shape.k` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.LocProd` and `GRHReadable.New.SemilocalField` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.Finset.StarStable` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.instSemilocalFieldLocProd` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Filling`, `GRHReadable.New.instStarRingLocProd`, `GRHReadable.New.Filling.Classes`, `GRHReadable.New.Filling.ideleM` and `GRHReadable.New.Filling.latticeMiddle` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Floors.PlaceData` (definitions bundle `GRHReadableT050` of this split); `GRHReadable.New.Floors.IntegralPlace` (definitions bundle `GRHReadableT051` of this split); `GRHReadable.New.integralOff` (definitions bundle `GRHReadableT053` of this split); `GRHReadable.New.Floors.PlaceData.groupMeasure` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Filling.instFintypeClasses`, `GRHReadable.New.Filling.scaledSiegelConst` and `GRHReadable.New.Filling.siegelConst` (definitions bundle `GRHReadableT080` of this split); `GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle` (definitions bundle `GRHReadableT094` of this split); `GRHReadable.New.Floors.PlaceData.congruenceSubgroup` (definitions bundle `GRHReadableT110` of this split); `GRHReadable.New.Filling.IsFillingData` (definitions bundle `GRHReadableT138` of this split); `GRHReadable.New.Floors.instFintypeCosets`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup.Cosets` and `GRHReadable.New.Floors.PlaceData.IntermediateGroup.massRatio` (definitions bundle `GRHReadableT139` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le` and `GRHReadable_New_Filling_IsFillingData_sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section

attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData end GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.GRHReadable.NNReal _root_.NNReal _root_.Fintype _root_.Filter _root_.Topology _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.OpenAddSubgroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Complex _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData _root_.ComplexOrder

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable]

lemma IsFillingData.exists_scaledSiegelConst_eq_and_massRatio_le
    [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Z : F.IntermediateGroup) :
    ∃ D : ℝ,
      0 < D ∧
      S.scaledSiegelConst = D * Fintype.card S.Classes * S.siegelConst ∧
      Z.massRatio ≤ F.measureH F.congruenceSubgroup *
        (F.groupMeasure F.congruenceSubgroup ^ 2 * Fintype.card Z.Cosets) * ENNReal.ofReal D := by
  sorry

end New.Filling
end GRHReadable
end
