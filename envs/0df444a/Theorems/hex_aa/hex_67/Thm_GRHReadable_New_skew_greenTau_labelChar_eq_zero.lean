-- Prove2me | Theorems.hex_aa.hex_67.Thm_GRHReadable_New_skew_greenTau_labelChar_eq_zero
-- name    : GRHReadable.New.skew_greenTau_labelChar_eq_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:17:38.19327+00:00
-- url     : https://prove2.me/theorems/aa67ec1c-5f48-5339-beeb-1bdc4ee5798d
-- title:
--   GRHReadable.New.skew_greenTau_labelChar_eq_zero: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.New.Hall.GRHReadable.New`, with `open GRHReadable`, `open _root_.Polynomial _root_.GRHReadable.New.Hall`):
--
--   ```lean
--   lemma skew_greenTau_labelChar_eq_zero (hc : IsLabel r c) {d : ℕ} (hP : Irreducible P)
--       (hP_label : IsLabel d P) (h_not_dvd : ¬P ∣ c) :
--       skew d (greenTau T P) (labelChar T c) = 0
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Hall` and `GRHReadable.New.IsLabel` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.greenTau`, `GRHReadable.New.instCommRingHall` and `GRHReadable.New.labelChar` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.IsFaithfulMulChar` and `GRHReadable.New.Hall.skew` (definitions bundle `GRHReadableT031` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Rows.hyperplaneSum_apply_eq_zero` and `GRHReadable.New.rankInner_labelChar` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_50.hex_95.Def_GRHReadableT025
import Definitions.hex_34.hex_37.Def_GRHReadableT031

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New

section LabelCharacters

open _root_.Polynomial _root_.GRHReadable.New.Hall

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  [IsFaithfulMulChar K T] [Fintype n] [DecidableEq n] {c P : k[X]}

lemma skew_greenTau_labelChar_eq_zero (hc : IsLabel r c) {d : ℕ} (hP : Irreducible P)
    (hP_label : IsLabel d P) (h_not_dvd : ¬P ∣ c) :
    skew d (greenTau T P) (labelChar T c) = 0 := by
  sorry

end LabelCharacters

end New
end GRHReadable
end
