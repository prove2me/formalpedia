-- Prove2me | Theorems.hex_8f.hex_d2.Thm_GRHReadable_New_DiscreteModule_trivialisedCocycles_hasFewCocycles_of_isShortExact
-- name    : GRHReadable.New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:26:38.824556+00:00
-- url     : https://prove2.me/theorems/8fd25816-442f-525c-8483-2114b4ed29a7
-- title:
--   GRHReadable.New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.AddSubgroup.GRHReadable.Function.GRHReadable.Nat.GRHReadable.Set.GRHReadable.New.DiscreteModule.trivialisedCocycles`, with `open GRHReadable`, `open _root_.GRHReadable.Function _root_.Function _root_.QuotientGroup _root_.MulAction _root_.Quotient _root_.QuotientGroup.Quotient _root_.MulAction.Quotient _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.GRHReadable.AddSubgroup _root_.AddSubgroup`):
--
--   ```lean
--   lemma hasFewCocycles_of_isShortExact (h_ses : A.IsShortExact ι π) (hA : A.HasFewCocycles X I k)
--       (hC : C.HasFewCocycles X I k) :
--       B.HasFewCocycles X I k ∧
--         (Nat.card B ^ k ≤ Nat.card (B.trivialisedCocycles X I) →
--           (map X I π).range = ⊤ ∧ Nat.card A ^ k ≤ Nat.card (A.trivialisedCocycles X I))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.DiscreteModule` and `GRHReadable.New.DiscreteModule.Hom` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.DiscreteModule.IsShortExact` (definitions bundle `GRHReadableT011` of this split); `GRHReadable.New.DiscreteModule.HasFewCocycles`, `GRHReadable.New.DiscreteModule.trivialisedCocycles` and `GRHReadable.New.DiscreteModule.trivialisedCocycles.map` (definitions bundle `GRHReadableT067` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.SelmerDatum.exists_length_tiedSelmer_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_f9.hex_6b.Def_GRHReadableT067

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section TrivialisedCocycles

open _root_.GRHReadable.Function _root_.Function _root_.QuotientGroup _root_.MulAction _root_.Quotient _root_.QuotientGroup.Quotient _root_.MulAction.Quotient _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.GRHReadable.AddSubgroup _root_.AddSubgroup

namespace New.DiscreteModule

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (X : Type) [MulAction G X]
  (I : Set G) (V : DiscreteModule R G) {A B C : DiscreteModule R G} {ι : A.Hom B} {π : B.Hom C}

namespace trivialisedCocycles

variable {X I V} {k : ℕ}

lemma hasFewCocycles_of_isShortExact (h_ses : A.IsShortExact ι π) (hA : A.HasFewCocycles X I k)
    (hC : C.HasFewCocycles X I k) :
    B.HasFewCocycles X I k ∧
      (Nat.card B ^ k ≤ Nat.card (B.trivialisedCocycles X I) →
        (map X I π).range = ⊤ ∧ Nat.card A ^ k ≤ Nat.card (A.trivialisedCocycles X I)) := by
  sorry

end trivialisedCocycles

end New.DiscreteModule

end TrivialisedCocycles

end GRHReadable
end
