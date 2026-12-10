-- Prove2me | Theorems.hex_83.hex_19.Thm_GRHReadable_New_shintani_lift_labelChar
-- name    : GRHReadable.New.shintani_lift_labelChar
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:25:20.7375+00:00
-- url     : https://prove2.me/theorems/83194da1-975b-5291-96d4-f93172bdc8df
-- title:
--   GRHReadable.New.shintani_lift_labelChar: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finite.GRHReadable.Finset.GRHReadable.Function.GRHReadable.Matrix.GRHReadable.New.Hall.GRHReadable.Subgroup.GRHReadable.New`, with `open GRHReadable`, `open _root_.Module _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Hall _root_.FiniteField _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.SemidirectProduct _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Function _root_.Function _root_.Subalgebra _root_.IsScalarTower`):
--
--   ```lean
--   lemma shintani_lift_labelChar (hc : IsLabel r c) :
--       Lift ℕ (labelChar T c) (labelChar T (c.map (algebraMap k k')))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Hall` and `GRHReadable.New.IsLabel` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.instCommRingHall` and `GRHReadable.New.labelChar` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.IsFaithfulMulChar` (definitions bundle `GRHReadableT031` of this split); `GRHReadable.New.Lift` (definitions bundle `GRHReadableT059` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.GaloisRep.Attached.isLabelledAt` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_1a.hex_fd.Def_GRHReadableT059

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New

open _root_.Module _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Hall _root_.FiniteField _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.SemidirectProduct _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Function _root_.Function _root_.Subalgebra _root_.IsScalarTower

variable {k k' n K : Type*} {r : ℕ} [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k']
  [Fintype n] [DecidableEq n] [Field K] [Algebra k K] [Algebra k' K] (hp : (finrank k k').Prime)
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] {c : k[X]}

variable [IsScalarTower k k' K]

include hp

lemma shintani_lift_labelChar (hc : IsLabel r c) :
    Lift ℕ (labelChar T c) (labelChar T (c.map (algebraMap k k'))) := by
  sorry

end New
end GRHReadable
end
