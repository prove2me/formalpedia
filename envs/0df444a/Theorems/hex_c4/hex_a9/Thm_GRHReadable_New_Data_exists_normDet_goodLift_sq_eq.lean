-- Prove2me | Theorems.hex_c4.hex_a9.Thm_GRHReadable_New_Data_exists_normDet_goodLift_sq_eq
-- name    : GRHReadable.New.Data.exists_normDet_goodLift_sq_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:16:58.370342+00:00
-- url     : https://prove2.me/theorems/c4a99fa6-4729-5a40-93f6-d43d62bf6049
-- title:
--   GRHReadable.New.Data.exists_normDet_goodLift_sq_eq: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.Module`):
--
--   ```lean
--   lemma exists_normDet_goodLift_sq_eq (j : D.LiftIndex) :
--       ∃ A : ℂ, A ≠ 0 ∧ ∀ ϑ : D.TameChar,
--         ((D.goodLift ϑ j).normDet : ℂ) ^ 2 =
--           (A * (D.descentPair ϑ j).twistFactor) ^ D.targetDim *
--             (D.rallisOnGood (D.spaceY 0) ϑ j).det
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.CMType` and `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.Space.Form` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Space.instInnerProductSpaceComplexForm` and `GRHReadable.New.Space.instNormedAddCommGroupForm` (definitions bundle `GRHReadableT095` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex`, `GRHReadable.New.Data.TameChar` and `GRHReadable.New.Data.t` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.residueLevelChar` and `GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.descentPair`, `GRHReadable.New.Data.goodForms`, `GRHReadable.New.Data.paramW`, `GRHReadable.New.Data.principalForms`, `GRHReadable.New.Data.signsW` and `GRHReadable.New.Data.spaceW` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Data.goodLift`, `GRHReadable.New.Data.hasGap_paramW`, `GRHReadable.New.Data.hasGap_signsY_paramW`, `GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms`, `GRHReadable.New.Data.signsY` and `GRHReadable.New.Data.spaceY` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.DescentPair.twistFactor` (definitions bundle `GRHReadableT166` of this split); `GRHReadable.New.Data.targetDim` (definitions bundle `GRHReadableT182` of this split); `GRHReadable.New.Data.rallisOnGood` (definitions bundle `GRHReadableT187` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.exists_chainDeterminant_one_div_eq` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_89.hex_e5.Def_GRHReadableT187

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.Module

attribute [local instance low] Fintype.ofFinite

section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]

variable {P : Parameters} (D : Data P)

lemma exists_normDet_goodLift_sq_eq (j : D.LiftIndex) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ ϑ : D.TameChar,
      ((D.goodLift ϑ j).normDet : ℂ) ^ 2 =
        (A * (D.descentPair ϑ j).twistFactor) ^ D.targetDim *
          (D.rallisOnGood (D.spaceY 0) ϑ j).det := by
  sorry

end

end New.Data

end
end GRHReadable
end
