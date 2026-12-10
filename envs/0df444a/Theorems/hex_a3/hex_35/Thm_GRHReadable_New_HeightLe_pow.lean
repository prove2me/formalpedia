-- Prove2me | Theorems.hex_a3.hex_35.Thm_GRHReadable_New_HeightLe_pow
-- name    : GRHReadable.New.HeightLe.pow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:44:34.402115+00:00
-- url     : https://prove2.me/theorems/a335ca8e-1da9-5d42-8eaa-735ddefeb787
-- title:
--   GRHReadable.New.HeightLe.pow: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.HeightLe`, with `open GRHReadable`, `open _root_.Algebra _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.IntermediateField _root_.IntermediateField.AdjoinSimple _root_.Padic _root_.PadicAlgCl`):
--
--   ```lean
--   lemma pow (hy : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.PrimePadicIso` (definitions bundle `GRHReadableT094` of this split); `GRHReadable.New.HeightLe` (definitions bundle `GRHReadableT110` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Data.heightLe_chainDeterminant_one_div`, `GRHReadable.New.Data.integral_forms_long` and `GRHReadable.New.TwistedLattice.covolume_add_index_nonneg` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_da.hex_1d.Def_GRHReadableT110

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.Algebra _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.IntermediateField _root_.IntermediateField.AdjoinSimple _root_.Padic _root_.PadicAlgCl

namespace New

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

namespace HeightLe

lemma pow (hy : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by
  sorry

end HeightLe

end New
end GRHReadable
end
