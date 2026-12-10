-- Prove2me | Theorems.hex_ae.hex_74.Thm_GRHReadable_New_labelChar_degree_bounds
-- name    : GRHReadable.New.labelChar_degree_bounds
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:16:30.873906+00:00
-- url     : https://prove2.me/theorems/ae74ebd1-5dc9-54d6-a25a-8411465e02c5
-- title:
--   GRHReadable.New.labelChar_degree_bounds: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.Hall.GRHReadable.New`, with `open GRHReadable`, `open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Hall _root_.Fintype _root_.ComplexOrder _root_.LinearMap _root_.Matrix.GeneralLinearGroup _root_.LinearMap.GeneralLinearGroup`):
--
--   ```lean
--   lemma labelChar_degree_bounds [DecidableEq n] (hc : IsLabel (Fintype.card n) c) :
--       let d := (labelChar T c).evalGL (n := n) 1
--       0 ≤ d.re ∧
--       ((1 - Fintype.card n / Nat.card k) / Nat.card k ^ Fintype.card n : ℝ) ≤
--         d / Nat.card (GL n k) * star d
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Hall` and `GRHReadable.New.IsLabel` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.instCommRingHall` and `GRHReadable.New.labelChar` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.Hall.evalGL` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.IsFaithfulMulChar` (definitions bundle `GRHReadableT031` of this split).
--
--   **Used by.** The proofs of `GRHReadable_New_Data_bad_types_rare`, `GRHReadable.New.Data.enough_forms`, `GRHReadable.New.Data.isSpread_goodPoincare`, `GRHReadable.New.IsLabel.isIrreducibleChar_labelChar` and `GRHReadable.New.Rows.twistFactor_ne_zero` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_50.hex_95.Def_GRHReadableT025
import Definitions.hex_24.hex_3e.Def_GRHReadableT027
import Definitions.hex_34.hex_37.Def_GRHReadableT031

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New

section LabelDegree

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Hall _root_.Fintype _root_.ComplexOrder _root_.LinearMap _root_.Matrix.GeneralLinearGroup _root_.LinearMap.GeneralLinearGroup

variable {k n : Type*} {r : ℕ}
  (K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] [Fintype n] {c : Polynomial k}

lemma labelChar_degree_bounds [DecidableEq n] (hc : IsLabel (Fintype.card n) c) :
    let d := (labelChar T c).evalGL (n := n) 1
    0 ≤ d.re ∧
    ((1 - Fintype.card n / Nat.card k) / Nat.card k ^ Fintype.card n : ℝ) ≤
      d / Nat.card (GL n k) * star d := by
  sorry

end LabelDegree

end New

end
end GRHReadable
end
