-- Prove2me | Theorems.hex_6f.hex_ad.Thm_GRHReadable_New_exists_isChar_descendsTo_labelChar
-- name    : GRHReadable.New.exists_isChar_descendsTo_labelChar
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:18:49.930988+00:00
-- url     : https://prove2.me/theorems/6fadcca5-cc94-537a-95d3-90aed2cda913
-- title:
--   GRHReadable.New.exists_isChar_descendsTo_labelChar: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Nat.GRHReadable.New.Hall.GRHReadable.TensorProduct.GRHReadable.New`, with `open GRHReadable`, `open _root_.Polynomial _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Hall _root_.ComplexConjugate _root_.LinearMap _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.FiniteField _root_.Function _root_.Fin _root_.IntermediateField _root_.IsGalois _root_.Units _root_.minpoly _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat`):
--
--   ```lean
--   lemma exists_isChar_descendsTo_labelChar [Finite L] (hP : Irreducible P) (hP_label : IsLabel r P)
--       (hx : Polynomial.aeval x P = 0) (hL_rank : finrank k L = r) :
--       ∃ Φ : GalSemidirect k k' (Fin r) → ℂ,
--
--         IsChar Φ ∧
--
--         DescendsTo Φ (greenCuspidal k (thetaChar T (Nat.card k ^ r) x)).mulMoebius ∧
--
--         DescendsTo Φ ((-1 : ℂ) ^ r • (labelChar T (P.map (algebraMap k k'))).mulMoebius)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Hall` and `GRHReadable.New.IsLabel` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.instAlgebraComplexHall`, `GRHReadable.New.instCommRingHall`, `GRHReadable.New.labelChar`, `GRHReadable.New.thetaChar`, `GRHReadable.New.Hall.greenCuspidal` and `GRHReadable.New.Hall.mulMoebius` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.IsChar` and `GRHReadable.New.IsFaithfulMulChar` (definitions bundle `GRHReadableT031` of this split); `GRHReadable.New.DescendsTo`, `GRHReadable.New.GalSemidirect` and `GRHReadable.New.galActionGL` (definitions bundle `GRHReadableT036` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.shintani_lift_labelChar` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_34.hex_37.Def_GRHReadableT031
import Definitions.hex_8a.hex_df.Def_GRHReadableT036

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isGalois_fixedFieldOf _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section TorusLift

namespace New

open _root_.Polynomial _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Hall _root_.ComplexConjugate _root_.LinearMap _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.FiniteField _root_.Function _root_.Fin _root_.IntermediateField _root_.IsGalois _root_.Units _root_.minpoly _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

attribute [local instance low] Fintype.ofFinite

variable {k L K : Type*} {r : ℕ}
  (k' : Type*) [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k'] [Field L]
  [Algebra k L] [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] {P : k[X]} {x : K}

lemma exists_isChar_descendsTo_labelChar [Finite L] (hP : Irreducible P) (hP_label : IsLabel r P)
    (hx : Polynomial.aeval x P = 0) (hL_rank : finrank k L = r) :
    ∃ Φ : GalSemidirect k k' (Fin r) → ℂ,

      IsChar Φ ∧

      DescendsTo Φ (greenCuspidal k (thetaChar T (Nat.card k ^ r) x)).mulMoebius ∧

      DescendsTo Φ ((-1 : ℂ) ^ r • (labelChar T (P.map (algebraMap k k'))).mulMoebius) := by
  sorry

end New

end TorusLift
end GRHReadable
end
