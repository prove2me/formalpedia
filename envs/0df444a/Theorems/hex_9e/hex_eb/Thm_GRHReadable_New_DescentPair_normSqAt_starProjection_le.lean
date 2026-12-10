-- Prove2me | Theorems.hex_9e.hex_eb.Thm_GRHReadable_New_DescentPair_normSqAt_starProjection_le
-- name    : GRHReadable.New.DescentPair.normSqAt_starProjection_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:06:22.872433+00:00
-- url     : https://prove2.me/theorems/9eebe33f-f646-5d2e-b4ac-590e6b13b75f
-- title:
--   GRHReadable.New.DescentPair.normSqAt_starProjection_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Matrix.GRHReadable.MonoidHom.GRHReadable.New.LevelPlaces.LevelForm.GRHReadable.New.DescentPair`, with `open GRHReadable`, `open _root_.LinearMap _root_.Complex _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.LinearMap.IsSymmetric _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Module _root_.GRHReadable.Matrix _root_.Matrix`):
--
--   ```lean
--   lemma normSqAt_starProjection_le {w : FinPlace E} (hw : star w ≠ w)
--       (hw_off : w ∉ O.places.conjClosure) {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
--       {Z : Submodule ℂ O.FormV} (he : IsCentralProj e₀)
--       (hZ : Z ≤ (O.groupAlgAction e₀).range ⊓
--         (O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)).ker)
--       {y : O.FormV} (hy : O.IsOrthogonalToFalseLifts e₀ Zᗮ y) (σ : ℂ ≃+* ℂ) :
--       normSqAt (Z.starProjection y) σ ≤ normSqAt y σ
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.ResField` and `GRHReadable.New.instInvolutiveStarFinPlace` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.Set.conjClosure` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.WeilData` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.IsCentralProj` (definitions bundle `GRHReadableT031` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.DescentPair`, `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair.residueLevelChar`, `GRHReadable.New.LevelPlaces.ChosenGL`, `GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm` and `GRHReadable.New.LevelPlaces.places` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.LevelPlaces.LevelForm.normSqAt` (definitions bundle `GRHReadableT128` of this split); `GRHReadable.New.DescentPair.IsOrthogonalToFalseLifts`, `GRHReadable.New.DescentPair.groupAlgAction`, `GRHReadable.New.DescentPair.heckePolyOnForms`, `GRHReadable.New.DescentPair.liftHeckeRoot` and `GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm` (definitions bundle `GRHReadableT162` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.IsComparisonOperator.norm_map_det_liftCompression_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_34.hex_37.Def_GRHReadableT031
import Definitions.hex_1b.hex_4f.Def_GRHReadableT162

section

attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New

namespace DescentPair

open _root_.LinearMap _root_.Complex _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.LinearMap.IsSymmetric _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Module _root_.GRHReadable.Matrix _root_.Matrix

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

lemma normSqAt_starProjection_le {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} (he : IsCentralProj e₀)
    (hZ : Z ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)).ker)
    {y : O.FormV} (hy : O.IsOrthogonalToFalseLifts e₀ Zᗮ y) (σ : ℂ ≃+* ℂ) :
    normSqAt (Z.starProjection y) σ ≤ normSqAt y σ := by
  sorry

end DescentPair

end New
end GRHReadable
end
