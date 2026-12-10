-- Prove2me | Theorems.hex_af.hex_9a.Thm_GRHReadable_New_Data_exists_transfersPeriods_first_last
-- name    : GRHReadable.New.Data.exists_transfersPeriods_first_last
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:47.107363+00:00
-- url     : https://prove2.me/theorems/af9a66ef-2c76-5858-bc4f-c6607a5b2c81
-- title:
--   GRHReadable.New.Data.exists_transfersPeriods_first_last: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Function.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.New.Exchange.GRHReadable.New.Space.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule`):
--
--   ```lean
--   theorem exists_transfersPeriods_first_last (D : Data P) : ∃ c : D.MFoldTwist → ℂˣ,
--       D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
--         (∏ s ∈ range D.m ×ˢ range D.m, D.turnRatio s.1 s.2) ∧
--       TransfersPeriods (.first D.m) (.last D.m) (vectorCountBound ^ D.m ^ 2) c
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.TwoGridPath.first` and `GRHReadable.New.TwoGridPath.last` (definitions bundle `GRHReadableT003` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Data` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.MFoldTwist` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.HasAbsUpToNormPower` (definitions bundle `GRHReadableT168` of this split); `GRHReadable.New.Data.TransfersPeriods` (definitions bundle `GRHReadableT170` of this split); `GRHReadable.New.Data.turnRatio` and `GRHReadable.New.Data.vectorCountBound` (definitions bundle `GRHReadableT175` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_8a.hex_99.Def_GRHReadableT168
import Definitions.hex_91.hex_dd.Def_GRHReadableT170
import Definitions.hex_b8.hex_29.Def_GRHReadableT175

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Data

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule

variable {P : Parameters} {D : Data P} {j : ℕ}

theorem exists_transfersPeriods_first_last (D : Data P) : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ s ∈ range D.m ×ˢ range D.m, D.turnRatio s.1 s.2) ∧
    TransfersPeriods (.first D.m) (.last D.m) (vectorCountBound ^ D.m ^ 2) c := by
  sorry

end New.Data

end
end GRHReadable
end
