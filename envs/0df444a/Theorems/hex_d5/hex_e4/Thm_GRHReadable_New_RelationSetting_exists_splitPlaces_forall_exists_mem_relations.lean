-- Prove2me | Theorems.hex_d5.hex_e4.Thm_GRHReadable_New_RelationSetting_exists_splitPlaces_forall_exists_mem_relations
-- name    : GRHReadable.New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:38:50.099094+00:00
-- url     : https://prove2.me/theorems/d5e442f9-a0e9-5322-b40f-ff9b452bd338
-- title:
--   GRHReadable.New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Function.GRHReadable.New.DiscreteModule.GRHReadable.New.IsLargeLevel.GRHReadable.New.RelationSetting`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.commutatorElement`, `open _root_.GRHReadable.New.IsLargeLevel in`):
--
--   ```lean
--   theorem exists_splitPlaces_forall_exists_mem_relations {p : ℕ} [NeZero p] (hp : D.Avoids p) :
--       ∃ (q : ℕ) (_ : NeZero q) (ι : Type) (_ : Fintype ι) (I : Set Gal(Ω/K))
--         (s : SplitPlaces m q I D.subgroup ι) (γ : ι → Gal(Ω/K)) (T : Finset (FinPlace K)),
--
--         (∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) ∧
--
--         D.localPrimes ⊆ T ∧
--
--         (∀ v ∈ T, ↑p ∉ v.asIdeal) ∧
--
--         s.FrobeniiDetectRoots ∧
--
--         (∀ i : ι, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i)) ∧
--
--         ∀ ν : ι → CharacterModule M,
--           (∀ z ∈ D.cocycles (Set.range s.v), ∑ i : ι, ν i (z (γ i)) = 0) →
--           ∃ y ∈ D.relations T, ∀ i : ι, y (s.φ i) = ν i
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.DiscreteModule` and `GRHReadable.New.FinPlace` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.instIsAlgClosureΩOfCharZero` and `GRHReadable.New.instIsProGaloisAlgEquivOfIsGalois` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.IsTameGeneratorFor`, `GRHReadable.New.RelationSetting`, `GRHReadable.New.RelationSetting.cocycles` and `GRHReadable.New.RelationSetting.relations` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.IsLargeLevel.SplitPlaces` (definitions bundle `GRHReadableT075` of this split); `GRHReadable.New.RelationSetting.Avoids` and `GRHReadable.New.IsLargeLevel.SplitPlaces.FrobeniiDetectRoots` (definitions bundle `GRHReadableT089` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Selmer.SelmerDatum.exists_length_tiedSelmer_le` and `GRHReadable.New.Selmer.exists_isKummerMap_notMem_span` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_46.hex_88.Def_GRHReadableT089

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.IsLargeLevel end GRHReadable.New.IsLargeLevel
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.commutatorElement

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]

namespace RelationSetting

variable {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

open _root_.GRHReadable.New.IsLargeLevel in
theorem exists_splitPlaces_forall_exists_mem_relations {p : ℕ} [NeZero p] (hp : D.Avoids p) :
    ∃ (q : ℕ) (_ : NeZero q) (ι : Type) (_ : Fintype ι) (I : Set Gal(Ω/K))
      (s : SplitPlaces m q I D.subgroup ι) (γ : ι → Gal(Ω/K)) (T : Finset (FinPlace K)),

      (∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) ∧

      D.localPrimes ⊆ T ∧

      (∀ v ∈ T, ↑p ∉ v.asIdeal) ∧

      s.FrobeniiDetectRoots ∧

      (∀ i : ι, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i)) ∧

      ∀ ν : ι → CharacterModule M,
        (∀ z ∈ D.cocycles (Set.range s.v), ∑ i : ι, ν i (z (γ i)) = 0) →
        ∃ y ∈ D.relations T, ∀ i : ι, y (s.φ i) = ν i := by
  sorry

end RelationSetting

end New

end
end GRHReadable
end
