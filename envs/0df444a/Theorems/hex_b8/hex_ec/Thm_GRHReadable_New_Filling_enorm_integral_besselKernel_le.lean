-- Prove2me | Theorems.hex_b8.hex_ec.Thm_GRHReadable_New_Filling_enorm_integral_besselKernel_le
-- name    : GRHReadable.New.Filling.enorm_integral_besselKernel_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:43:27.846893+00:00
-- url     : https://prove2.me/theorems/b8ece892-2a7c-5255-b221-44d92c59703c
-- title:
--   GRHReadable.New.Filling.enorm_integral_besselKernel_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.Set.GRHReadable.New.Filling`, with `open GRHReadable`, `open _root_.DoubleCoset _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Set _root_.Set _root_.ENNReal`):
--
--   ```lean
--   theorem enorm_integral_besselKernel_le [HasPrimitiveRoot5040 E] {γ : S.G E} (h_near : S.IsNear γ)
--       (h_disc : S.termDisc γ ≠ 0) {ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ≥0∞}
--       (ω_meas : Measurable ω) (ω_le : ∀ y : NumberField.InfinitePlace E → 𝔰.G₁, ω y ≤ 1)
--       (ω_inv : ∀ t y : NumberField.InfinitePlace E → 𝔰.G₁,
--         (∀ v : NumberField.InfinitePlace E, t v ∈ besselFixer) → ω (t * y) = ω y)
--       (ω_box : ∀ (y : NumberField.InfinitePlace E → 𝔰.G₁) (v : NumberField.InfinitePlace E),
--         ω y ≠ 0 → InCut (y v) S.b → y v ∈ frameBox S.frameBoxRadius)
--       {ε : ℝ} (hε : 0 ≤ ε)
--       (h_pairingBound : ∏ v : NumberField.InfinitePlace E,
--         pairingBoundSq (S.ratToInf γ v) (S.besselSystem v).deg
--         S.frameBoxRadius (Fintype.card (S.besselSystem v).Index) ≤ ε ^ 2) :
--       ‖∫ y : NumberField.InfinitePlace E → 𝔰.G₁, (ω y).toReal • S.besselKernel .cut γ y‖ₑ ≤
--         .ofReal ε +
--         ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁,
--           ω y * ‖S.besselKernel .full γ y - S.besselKernel .cut γ y‖ₑ
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.instMeasurableSpaceMatrix_solutions` and `GRHReadable.New.isIntegral_rat` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape`, `GRHReadable.New.instDecidableEqInfinitePlace_solutions`, `GRHReadable.New.Shape.BesselIndex`, `GRHReadable.New.Shape.MiddleIndex`, `GRHReadable.New.Shape.middleGram` and `GRHReadable.New.Shape.Form.splitGram` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.Core.numInfPlaces` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType`, `GRHReadable.New.Shape.Form.G` and `GRHReadable.New.Shape.Form.besselFixer` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.HasPrimitiveRoot5040` and `GRHReadable.New.measureSpaceU` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.InCut`, `GRHReadable.New.BesselSystem`, `GRHReadable.New.FullOrCut`, `GRHReadable.New.RealPlace.isHermitianInvolution_J₁` and `GRHReadable.New.Shape.G₁` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.Filling`, `GRHReadable.New.Filling.G` and `GRHReadable.New.Filling.ratToInf` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.frameBox` and `GRHReadable.New.pairingBoundSq` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.Filling.termDisc` (definitions bundle `GRHReadableT063` of this split); `GRHReadable.New.Filling.BesselCoord` and `GRHReadable.New.Filling.besselKernel` (definitions bundle `GRHReadableT065` of this split); `GRHReadable.New.Filling.frameBoxRadius` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Filling.IsAdmissible` (definitions bundle `GRHReadableT080` of this split); `GRHReadable.New.Filling.IsNear` (definitions bundle `GRHReadableT116` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Filling.enorm_amplitudeSum_le_orbitBound_top` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_47.hex_a4.Def_GRHReadableT116

section

attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section SizeOfBlocks

open _root_.DoubleCoset _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Set _root_.Set _root_.ENNReal

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {T : Set (S.G E)}

variable [S.IsAdmissible]

theorem enorm_integral_besselKernel_le [HasPrimitiveRoot5040 E] {γ : S.G E} (h_near : S.IsNear γ)
    (h_disc : S.termDisc γ ≠ 0) {ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ≥0∞}
    (ω_meas : Measurable ω) (ω_le : ∀ y : NumberField.InfinitePlace E → 𝔰.G₁, ω y ≤ 1)
    (ω_inv : ∀ t y : NumberField.InfinitePlace E → 𝔰.G₁,
      (∀ v : NumberField.InfinitePlace E, t v ∈ besselFixer) → ω (t * y) = ω y)
    (ω_box : ∀ (y : NumberField.InfinitePlace E → 𝔰.G₁) (v : NumberField.InfinitePlace E),
      ω y ≠ 0 → InCut (y v) S.b → y v ∈ frameBox S.frameBoxRadius)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h_pairingBound : ∏ v : NumberField.InfinitePlace E,
      pairingBoundSq (S.ratToInf γ v) (S.besselSystem v).deg
      S.frameBoxRadius (Fintype.card (S.besselSystem v).Index) ≤ ε ^ 2) :
    ‖∫ y : NumberField.InfinitePlace E → 𝔰.G₁, (ω y).toReal • S.besselKernel .cut γ y‖ₑ ≤
      .ofReal ε +
      ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁,
        ω y * ‖S.besselKernel .full γ y - S.besselKernel .cut γ y‖ₑ := by
  sorry

end New.Filling

end SizeOfBlocks
end GRHReadable
end
