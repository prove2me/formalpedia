-- Prove2me | Theorems.hex_90.hex_f5.Thm_GRHReadable_New_Data_CriticalPair_ratio_eq_algPart_div
-- name    : GRHReadable.New.Data.CriticalPair.ratio_eq_algPart_div
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:59:17.963335+00:00
-- url     : https://prove2.me/theorems/90f50450-2067-5ae7-81bc-1157fb317451
-- title:
--   GRHReadable.New.Data.CriticalPair.ratio_eq_algPart_div: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.New.Data.CriticalPair`, with `open GRHReadable`, `open _root_.Fintype`, `open scoped _root_.ComplexOrder in`):
--
--   ```lean
--   theorem ratio_eq_algPart_div (H : p.HasLiftRank n) (ϑ : D.TameChar) :
--       p.ratio ϑ = algPart H ϑ / algPart H TameChar.one
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Data` and `GRHReadable.New.Data.TameChar` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.CriticalPair`, `GRHReadable.New.Data.CriticalPair.HasLiftRank`, `GRHReadable.New.Data.CriticalPair.algPart` and `GRHReadable.New.Data.TameChar.one` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.CriticalPair.ratio` (definitions bundle `GRHReadableT158` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Data.CriticalPair.ratio_eq_integralAlgebraicPart_div`, `GRHReadable_New_Data_heightLe_inv_heckeValueProd_div` and `GRHReadable.New.Data.heightLe_inv_ratio` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Data.CriticalPair

open _root_.Fintype

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]

open scoped _root_.ComplexOrder in
theorem ratio_eq_algPart_div (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    p.ratio ϑ = algPart H ϑ / algPart H TameChar.one := by
  sorry

end New.Data.CriticalPair

end GRHReadable
end
