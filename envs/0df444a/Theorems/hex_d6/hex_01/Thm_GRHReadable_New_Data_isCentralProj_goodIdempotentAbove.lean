-- Prove2me | Theorems.hex_d6.hex_01.Thm_GRHReadable_New_Data_isCentralProj_goodIdempotentAbove
-- name    : GRHReadable.New.Data.isCentralProj_goodIdempotentAbove
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:14:30.132014+00:00
-- url     : https://prove2.me/theorems/d601995e-49d6-5b16-abef-4b96fb142d40
-- title:
--   GRHReadable.New.Data.isCentralProj_goodIdempotentAbove: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.New.Filling.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.Module _root_.Submodule _root_.GRHReadable.New.Filling _root_.Fintype`):
--
--   ```lean
--   lemma isCentralProj_goodIdempotentAbove (i : Fin 2) : IsCentralProj (D.goodIdempotentAbove i)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace` and `GRHReadable.New.ResField` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.IsCentralProj` (definitions bundle `GRHReadableT031` of this split); `GRHReadable.New.Filling` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex` and `GRHReadable.New.Data.shape` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.filling` (definitions bundle `GRHReadableT170` of this split); `GRHReadable.New.Data.goodIdempotentAbove` (definitions bundle `GRHReadableT184` of this split).
--
--   **Used by.** The proofs of `GRHReadable_New_Data_bad_types_rare`, `GRHReadable.New.Data.enough_forms`, `GRHReadable.New.Data.isSpread_goodPoincare` and `GRHReadable.New.Rows.twistFactor_ne_zero` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_68.hex_58.Def_GRHReadableT184

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi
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

lemma isCentralProj_goodIdempotentAbove (i : Fin 2) : IsCentralProj (D.goodIdempotentAbove i) := by
  sorry

end Spreading

end New.Data
end GRHReadable
end
