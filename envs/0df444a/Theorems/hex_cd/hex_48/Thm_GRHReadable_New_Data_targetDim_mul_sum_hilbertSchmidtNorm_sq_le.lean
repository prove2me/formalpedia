-- Prove2me | Theorems.hex_cd.hex_48.Thm_GRHReadable_New_Data_targetDim_mul_sum_hilbertSchmidtNorm_sq_le
-- name    : GRHReadable.New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:21:17.652055+00:00
-- url     : https://prove2.me/theorems/cd483d94-db17-5bb8-9e86-b9cd39137608
-- title:
--   GRHReadable.New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.New.Filling.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.Module _root_.Submodule _root_.GRHReadable.New.Filling _root_.Fintype`):
--
--   ```lean
--   lemma targetDim_mul_sum_hilbertSchmidtNorm_sq_le [Fintype D.chosenGL] :
--       D.targetDim * ∑ s : D.chosenGL,
--           hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
--             D.scaledPoincare) ^ 2 ≤
--         card D.chosenGL * ((1 + 9 / D.b ^ 4) * D.filling.sourceDim ^ 2)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.ResField` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.instDecidableEqInfinitePlace_solutions`, `GRHReadable.New.instFinComplexSpaceComplex`, `GRHReadable.New.instFinComplexSpaceForallOfFintype` and `GRHReadable.New.FinComplexSpace` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.Core.numInfPlaces` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType` and `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.BesselSystem` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.hilbertSchmidtNorm` (definitions bundle `GRHReadableT043` of this split); `GRHReadable.New.Filling.Classes` and `GRHReadable.New.Filling` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.Filling.BesselCoord` (definitions bundle `GRHReadableT065` of this split); `GRHReadable.New.Space.Form` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Filling.instFintypeClasses` and `GRHReadable.New.Filling.sourceDim` (definitions bundle `GRHReadableT080` of this split); `GRHReadable.New.Space.instInnerProductSpaceComplexForm` and `GRHReadable.New.Space.instNormedAddCommGroupForm` (definitions bundle `GRHReadableT095` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex` and `GRHReadable.New.Data.shape` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.ChosenPlace`, `GRHReadable.New.Data.b`, `GRHReadable.New.Data.chosenGL`, `GRHReadable.New.Data.chosenPlace`, `GRHReadable.New.Data.paramW`, `GRHReadable.New.Data.principalForms` and `GRHReadable.New.Data.principalRep` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.hasGap_signsY_paramW`, `GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms`, `GRHReadable.New.Data.signsY` and `GRHReadable.New.Data.spaceY` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.filling` (definitions bundle `GRHReadableT170` of this split); `GRHReadable.New.Data.targetDim` (definitions bundle `GRHReadableT182` of this split); `GRHReadable.New.Data.scaledPoincare` (definitions bundle `GRHReadableT190` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.isSpread_goodPoincare` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_50.hex_1a.Def_GRHReadableT190

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Data

variable {P : Parameters} (D : Data P)

section Spreading

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Filling _root_.Fintype

lemma targetDim_mul_sum_hilbertSchmidtNorm_sq_le [Fintype D.chosenGL] :
    D.targetDim * ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
          D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + 9 / D.b ^ 4) * D.filling.sourceDim ^ 2) := by
  sorry

end Spreading

end New.Data
end GRHReadable
end
