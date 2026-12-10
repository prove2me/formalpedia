-- Prove2me | Theorems.hex_7f.hex_f2.Thm_GRHReadable_New_exists_rankInner_labelChar_eq_finMean
-- name    : GRHReadable.New.exists_rankInner_labelChar_eq_finMean
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:12:17.423788+00:00
-- url     : https://prove2.me/theorems/7ff2c476-065b-5859-bb2e-a84de64e9600
-- title:
--   GRHReadable.New.exists_rankInner_labelChar_eq_finMean: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Nat.GRHReadable.New.Hall.GRHReadable.TensorProduct.GRHReadable.New`, with `open GRHReadable`, `open _root_.Polynomial _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Hall _root_.ComplexConjugate _root_.LinearMap _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.FiniteField _root_.Function _root_.Fin _root_.IntermediateField _root_.IsGalois _root_.Units _root_.minpoly _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat`):
--
--   ```lean
--   lemma exists_rankInner_labelChar_eq_finMean (hP : Irreducible P) (hx : Polynomial.aeval x P = 0)
--       (hx_int : IsIntegral k' x) [FiniteDimensional k' k'⟮x⟯] [Finite k'⟮x⟯] {n : ℕ} {c : k'[X]}
--       (hc : IsLabel n c) (h_dvd : c ∣ P.map (algebraMap k k')) :
--       ∃ b : ℕ, ∃ a : Fin b → ℕ,
--
--         (∀ z : K, Polynomial.aeval z c = 0 → ∃ j : Fin b, ∃ v < finrank k' k'⟮x⟯,
--           a j < P.natDegree ∧ z ^ Nat.card k' ^ v = x ^ Nat.card k ^ a j) ∧
--
--         b * finrank k' k'⟮x⟯ = n ∧
--
--         ∀ B : Hall k',
--           (-1) ^ n * rankInner n (labelChar T c) (mulMoebius B) =
--             finMean fun u : Fin b → k'⟮x⟯ˣ ↦
--               (∏ j : Fin b, conj (thetaChar T (Nat.card k'⟮x⟯) (x ^ Nat.card k ^ a j) (u j))) *
--                 B (simClassOf (LinearMap.mulLeft k' fun j : Fin b ↦ (u j).val))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Hall`, `GRHReadable.New.IsLabel` and `GRHReadable.New.simClassOf` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.finMean` (definitions bundle `GRHReadableT021` of this split); `GRHReadable.New.instCommRingHall`, `GRHReadable.New.labelChar`, `GRHReadable.New.thetaChar` and `GRHReadable.New.Hall.mulMoebius` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.IsFaithfulMulChar` and `GRHReadable.New.Hall.rankInner` (definitions bundle `GRHReadableT031` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.exists_isChar_descendsTo_labelChar` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_50.hex_95.Def_GRHReadableT025
import Definitions.hex_34.hex_37.Def_GRHReadableT031

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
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

lemma exists_rankInner_labelChar_eq_finMean (hP : Irreducible P) (hx : Polynomial.aeval x P = 0)
    (hx_int : IsIntegral k' x) [FiniteDimensional k' k'⟮x⟯] [Finite k'⟮x⟯] {n : ℕ} {c : k'[X]}
    (hc : IsLabel n c) (h_dvd : c ∣ P.map (algebraMap k k')) :
    ∃ b : ℕ, ∃ a : Fin b → ℕ,

      (∀ z : K, Polynomial.aeval z c = 0 → ∃ j : Fin b, ∃ v < finrank k' k'⟮x⟯,
        a j < P.natDegree ∧ z ^ Nat.card k' ^ v = x ^ Nat.card k ^ a j) ∧

      b * finrank k' k'⟮x⟯ = n ∧

      ∀ B : Hall k',
        (-1) ^ n * rankInner n (labelChar T c) (mulMoebius B) =
          finMean fun u : Fin b → k'⟮x⟯ˣ ↦
            (∏ j : Fin b, conj (thetaChar T (Nat.card k'⟮x⟯) (x ^ Nat.card k ^ a j) (u j))) *
              B (simClassOf (LinearMap.mulLeft k' fun j : Fin b ↦ (u j).val)) := by
  sorry

end New

end TorusLift
end GRHReadable
end
