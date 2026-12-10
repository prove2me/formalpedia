-- Prove2me | Theorems.hex_cf.hex_fa.Thm_GRHReadable_New_IsLargeLevel_SplitPlaces_card_trivialised_of_isHigmanProjective
-- name    : GRHReadable.New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:33:56.330771+00:00
-- url     : https://prove2.me/theorems/cffad717-adde-50e9-b8a8-10a0b4518297
-- title:
--   GRHReadable.New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.AddMonoidHom.GRHReadable.AddSubgroup.GRHReadable.Finset.GRHReadable.Nat.GRHReadable`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.Nat _root_.Nat _root_.NeZero _root_.Fintype _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Submodule.AddMonoidHom`):
--
--   ```lean
--   lemma New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective {G K R ι : Type} [Group G]
--       [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω]
--       [IsProGalois G K Ω] [CommRing R] {l N : ℕ} [Fact l.Prime] [NeZero N] {V : DiscreteModule R G}
--       {I : Set G} {U : OpenNormalSubgroup G} (s : SplitPlaces l N I U ι) [Fintype ι] {z : G} {n : ℕ}
--       (hV_fin : V.FiniteKilledFixedInj l U z n)
--       (hV_proj : V.IsHigmanProjective U.toOpenSubgroup.toSubgroup)
--       (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U → (∀ i : ι, unitsRep (s.φ i) r = r) →
--         unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0) :
--
--       V.HasFewCocycles (PlaceAboveLevel N) I (Fintype.card ι + 1) ∧
--
--       ((cyclotomicCharMod Ω l z).val = n → IsTotallyComplex K →
--         Nat.card (V.trivialisedCocycles (PlaceAboveLevel N) I) =
--           Nat.card V ^ (Fintype.card ι + 1))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.DiscreteModule` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.DiscreteUnits` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.IsProGalois` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.unitsRep` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.cyclotomicCharMod` (definitions bundle `GRHReadableT007` of this split); `GRHReadable.New.fixedFieldOf`, `GRHReadable.New.instFactIsOpenCoeSubgroup_solutions`, `GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions` and `GRHReadable.New.instIsProGaloisSubtypeMemSubgroupIntermediateFieldFixedFieldOf` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.DiscreteModule.FiniteKilledFixedInj` and `GRHReadable.New.DiscreteModule.IsHigmanProjective` (definitions bundle `GRHReadableT011` of this split); `GRHReadable.New.EmbeddedNumberField` and `GRHReadable.New.unitsModule` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.DiscreteModule.HasFewCocycles` and `GRHReadable.New.DiscreteModule.trivialisedCocycles` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.PlaceAboveLevel` (definitions bundle `GRHReadableT068` of this split); `GRHReadable.New.IsLargeLevel.fixedSUnits` (definitions bundle `GRHReadableT074` of this split); `GRHReadable.New.IsLargeLevel.SplitPlaces` (definitions bundle `GRHReadableT075` of this split); `GRHReadable.New.instMulActionPlaceAboveLevel` (definitions bundle `GRHReadableT089` of this split); `GRHReadable.New.DiscreteModule.H0` (definitions bundle `GRHReadableT194` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.IsLargeLevel.SplitPlaces.card_trivialisedCocycles_eq_of_isHigmanProjective`, `GRHReadable.New.RelationSetting.exists_hasFewCocycles_torsion` and `GRHReadable.New.Selmer.SelmerDatum.exists_length_tiedSelmer_le` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_46.hex_88.Def_GRHReadableT089

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section ProjectiveCount

open _root_.NumberField _root_.GRHReadable.Nat _root_.Nat _root_.NeZero _root_.Fintype _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Submodule.AddMonoidHom

attribute [local instance low] Fintype.ofFinite

lemma New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective {G K R ι : Type} [Group G]
    [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] [CommRing R] {l N : ℕ} [Fact l.Prime] [NeZero N] {V : DiscreteModule R G}
    {I : Set G} {U : OpenNormalSubgroup G} (s : SplitPlaces l N I U ι) [Fintype ι] {z : G} {n : ℕ}
    (hV_fin : V.FiniteKilledFixedInj l U z n)
    (hV_proj : V.IsHigmanProjective U.toOpenSubgroup.toSubgroup)
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U → (∀ i : ι, unitsRep (s.φ i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0) :

    V.HasFewCocycles (PlaceAboveLevel N) I (Fintype.card ι + 1) ∧

    ((cyclotomicCharMod Ω l z).val = n → IsTotallyComplex K →
      Nat.card (V.trivialisedCocycles (PlaceAboveLevel N) I) =
        Nat.card V ^ (Fintype.card ι + 1)) := by
  sorry

end ProjectiveCount

end GRHReadable
end
