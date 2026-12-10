-- Prove2me | Theorems.hex_55.hex_18.Thm_GRHReadable_New_RelationSetting_exists_hasFewCocycles_torsion
-- name    : GRHReadable.New.RelationSetting.exists_hasFewCocycles_torsion
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:38:25.016337+00:00
-- url     : https://prove2.me/theorems/55184566-fe90-5d5c-a32b-9de735ab6664
-- title:
--   GRHReadable.New.RelationSetting.exists_hasFewCocycles_torsion: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Function.GRHReadable.New.DiscreteModule.GRHReadable.New.IsLargeLevel.GRHReadable.Subgroup.GRHReadable.New.RelationSetting`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.IsLargeLevel`):
--
--   ```lean
--   lemma exists_hasFewCocycles_torsion (hκ : Continuous κ)
--       (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) [Finite M] (hm : ℓ ∣ m) {c : Gal(Ω/K)}
--       (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
--         (h_card : Nat.card (M.torsion ℓ) = ℓ)
--       {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] {I : Set Gal(Ω/K)}
--       (s : SplitPlaces (K := K) m q I D.subgroup ι) (h_detect : s.FrobeniiDetectRoots) :
--       ∃ (O : OpenNormalSubgroup Gal(Ω/K)) (I' : Set Gal(Ω/K))
--         (s' : SplitPlaces (K := K) ℓ q I' O (ι ⊕ Bool)), Set.range s.v ⊆ Set.range s'.v ∧
--         (M.torsion ℓ).HasFewCocycles (PlaceAboveLevel q) I' (card ι + 3)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.DiscreteModule` and `GRHReadable.New.FinPlace` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.instIsAlgClosureΩOfCharZero` and `GRHReadable.New.instIsProGaloisAlgEquivOfIsGalois` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.RelationSetting` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.DiscreteModule.HasFewCocycles` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.PlaceAboveLevel` (definitions bundle `GRHReadableT068` of this split); `GRHReadable.New.IsLargeLevel.SplitPlaces` (definitions bundle `GRHReadableT075` of this split); `GRHReadable.New.DiscreteModule.torsion` (definitions bundle `GRHReadableT083` of this split); `GRHReadable.New.instMulActionPlaceAboveLevel` and `GRHReadable.New.IsLargeLevel.SplitPlaces.FrobeniiDetectRoots` (definitions bundle `GRHReadableT089` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_isKummerMap_notMem_span` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_35.hex_71.Def_GRHReadableT083
import Definitions.hex_46.hex_88.Def_GRHReadableT089

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.IsLargeLevel end GRHReadable.New.IsLargeLevel
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.IsLargeLevel

namespace RelationSetting

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)
  {ℓ : ℕ} [Fact ℓ.Prime]

section Procyclic

variable {κ : Gal(Ω/K) →* ℤ_[ℓ]ˣ}

lemma exists_hasFewCocycles_torsion (hκ : Continuous κ)
    (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) [Finite M] (hm : ℓ ∣ m) {c : Gal(Ω/K)}
    (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
      (h_card : Nat.card (M.torsion ℓ) = ℓ)
    {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] {I : Set Gal(Ω/K)}
    (s : SplitPlaces (K := K) m q I D.subgroup ι) (h_detect : s.FrobeniiDetectRoots) :
    ∃ (O : OpenNormalSubgroup Gal(Ω/K)) (I' : Set Gal(Ω/K))
      (s' : SplitPlaces (K := K) ℓ q I' O (ι ⊕ Bool)), Set.range s.v ⊆ Set.range s'.v ∧
      (M.torsion ℓ).HasFewCocycles (PlaceAboveLevel q) I' (card ι + 3) := by
  sorry

end Procyclic

end RelationSetting

end New

end
end GRHReadable
end
