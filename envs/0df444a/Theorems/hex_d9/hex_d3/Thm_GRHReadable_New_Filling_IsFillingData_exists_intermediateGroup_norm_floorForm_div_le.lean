-- Prove2me | Theorems.hex_d9.hex_d3.Thm_GRHReadable_New_Filling_IsFillingData_exists_intermediateGroup_norm_floorForm_div_le
-- name    : GRHReadable.New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:51:48.949772+00:00
-- url     : https://prove2.me/theorems/d9d342f5-e3b4-5a10-a13f-258d9492de50
-- title:
--   GRHReadable.New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.MeasureTheory.GRHReadable.New.Floors.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.GRHReadable.New.Floors.PlaceData.GRHReadable.New.Filling`, with `open GRHReadable`, `open _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData`):
--
--   ```lean
--   theorem IsFillingData.exists_intermediateGroup_norm_floorForm_div_le {E : Type} {𝔰 : Shape}
--       [Field E] [CMType E]
--       [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
--       {P : IntegralPlace (LocProd T)}
--       {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
--         5)}
--       (hF : S.IsFillingData T F) (Sg : Finset (S.chosenPlaces 0))
--       (d : ∀ w : S.chosenPlaces 0, S.FrameVector w) [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] :
--       ∃ Z : F.IntermediateGroup,
--         (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val) ∧
--         ∀ p q : ℕ → (LocProd T)ˣ,
--           0 ≤ F.floorForm 0 p q Z.besselVector 1 / Z.massRatio.toReal ∧
--           ‖F.floorForm 0 p q Z.besselVector 1 / Z.massRatio.toReal‖ ≤
--             (1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.LocField`, `GRHReadable.New.ResField`, `GRHReadable.New.U`, `GRHReadable.New.instMeasureSpaceLocField`, `GRHReadable.New.instStarRing𝔸f` and `GRHReadable.New.𝔸f` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape`, `GRHReadable.New.Shape.BesselIndex`, `GRHReadable.New.Shape.MiddleIndex` and `GRHReadable.New.Shape.Form.splitGram` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.CMType` and `GRHReadable.New.Shape.Form.G` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Shape.k` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.LocProd`, `GRHReadable.New.WeilData` and `GRHReadable.New.SemilocalField` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.unitaryLevel` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.Finset.StarStable` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.instSemilocalFieldLocProd` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Filling`, `GRHReadable.New.instStarRingLocProd`, `GRHReadable.New.Filling.GFin`, `GRHReadable.New.Filling.ResidueGL`, `GRHReadable.New.Filling.ideleM`, `GRHReadable.New.Filling.latticeMiddle`, `GRHReadable.New.Filling.latticeStabilizer` and `GRHReadable.New.Filling.reduction` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Floors.PlaceData` (definitions bundle `GRHReadableT050` of this split); `GRHReadable.New.Floors.IntegralPlace` and `GRHReadable.New.Floors.IntegralPlace.integers` (definitions bundle `GRHReadableT051` of this split); `GRHReadable.New.integralOff` (definitions bundle `GRHReadableT053` of this split); `GRHReadable.New.Filling.IsAdmissible` (definitions bundle `GRHReadableT080` of this split); `GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle` (definitions bundle `GRHReadableT094` of this split); `GRHReadable.New.Floors.PlaceData.floorForm` (definitions bundle `GRHReadableT096` of this split); `GRHReadable.New.Floors.PlaceData.congruenceSubgroup` (definitions bundle `GRHReadableT110` of this split); `GRHReadable.New.Filling.FrameVector`, `GRHReadable.New.Filling.IsFillingData` and `GRHReadable.New.Filling.fixer` (definitions bundle `GRHReadableT138` of this split); `GRHReadable.New.Filling.toPlaces`, `GRHReadable.New.Floors.instFintypeCosets`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup.Cosets`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup.besselVector` and `GRHReadable.New.Floors.PlaceData.IntermediateGroup.massRatio` (definitions bundle `GRHReadableT139` of this split).
--
--   **Used by.** The proofs of `GRHReadable_New_Filling_IsFillingData_exists_intermediateGroup_sieveSystem` and `GRHReadable.New.Filling.sum_norm_sum_cosetAmplitude_sq_le` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section

attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData end GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Filling

open _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData

theorem IsFillingData.exists_intermediateGroup_norm_floorForm_div_le {E : Type} {𝔰 : Shape}
    [Field E] [CMType E]
    [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
    {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Sg : Finset (S.chosenPlaces 0))
    (d : ∀ w : S.chosenPlaces 0, S.FrameVector w) [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] :
    ∃ Z : F.IntermediateGroup,
      (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val) ∧
      ∀ p q : ℕ → (LocProd T)ˣ,
        0 ≤ F.floorForm 0 p q Z.besselVector 1 / Z.massRatio.toReal ∧
        ‖F.floorForm 0 p q Z.besselVector 1 / Z.massRatio.toReal‖ ≤
          (1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg := by
  sorry

end New.Filling
end GRHReadable
end
