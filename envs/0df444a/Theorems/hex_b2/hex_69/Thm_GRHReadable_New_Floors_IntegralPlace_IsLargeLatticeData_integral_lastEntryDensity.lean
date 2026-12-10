-- Prove2me | Theorems.hex_b2.hex_69.Thm_GRHReadable_New_Floors_IntegralPlace_IsLargeLatticeData_integral_lastEntryDensity
-- name    : GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:54:59.12221+00:00
-- url     : https://prove2.me/theorems/b269dd09-a374-56cd-9b59-df03abcdbe40
-- title:
--   GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Function.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.New.Floors.FloorGroups.GRHReadable.New.Floors.PlaceData.GRHReadable.New.SemilocalField.GRHReadable.Set.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.ENNReal _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.ComplexOrder _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.PlaceData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset`):
--
--   ```lean
--   lemma integral_lastEntryDensity {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
--       (Z : F.IntermediateGroup)
--       (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N) (ξ : A) :
--       let f (t : A) : ℂ := P.ψ (ξ * t) *
--         lastEntryDensity π Z (update p 𝔰.ϱ (unitOrOne t)) (update q 𝔰.ϱ (unitOrOne t))
--       Integrable f ∧ ∫ t : A, f t = F.floorForm 𝔰.ϱ p q Z.besselVector
--         fun x : (latticeMiddleGram 𝔰 N).G ↦
--           P.ψ (ξ * (latticeMiddleGram 𝔰 N).frameGram x.val 𝔰.top 𝔰.top)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Shape`, `GRHReadable.New.Shape.BesselIndex`, `GRHReadable.New.Shape.MiddleIndex`, `GRHReadable.New.Shape.top`, `GRHReadable.New.Shape.Form.frameGram` and `GRHReadable.New.Shape.Form.splitGram` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.unitOrOne` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.Floors.IsHermitianUnit` and `GRHReadable.New.Shape.Form.G` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.SemilocalField` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.Floors.Place` (definitions bundle `GRHReadableT024` of this split); `GRHReadable.New.latticeMiddleGram` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.Floors.PlaceData` (definitions bundle `GRHReadableT050` of this split); `GRHReadable.New.Floors.IntegralPlace` (definitions bundle `GRHReadableT051` of this split); `GRHReadable.New.Floors.PlaceData.floorForm` (definitions bundle `GRHReadableT096` of this split); `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData` (definitions bundle `GRHReadableT110` of this split); `GRHReadable.New.Floors.instFintypeCosets`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup`, `GRHReadable.New.Floors.PlaceData.lastEntryDensity`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup.Cosets` and `GRHReadable.New.Floors.PlaceData.IntermediateGroup.besselVector` (definitions bundle `GRHReadableT139` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Filling.sum_norm_sum_cosetAmplitude_sq_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_4a.hex_92.Def_GRHReadableT096
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section

attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.ENNReal _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.ComplexOrder _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.PlaceData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

section TopDensity

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {j : Type} [Fintype j] {N : A}

variable {π : Aˣ} [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]

namespace IntegralPlace.IsLargeLatticeData

lemma integral_lastEntryDensity {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N) (ξ : A) :
    let f (t : A) : ℂ := P.ψ (ξ * t) *
      lastEntryDensity π Z (update p 𝔰.ϱ (unitOrOne t)) (update q 𝔰.ϱ (unitOrOne t))
    Integrable f ∧ ∫ t : A, f t = F.floorForm 𝔰.ϱ p q Z.besselVector
      fun x : (latticeMiddleGram 𝔰 N).G ↦
        P.ψ (ξ * (latticeMiddleGram 𝔰 N).frameGram x.val 𝔰.top 𝔰.top) := by
  sorry

end IntegralPlace.IsLargeLatticeData

end TopDensity

end New.Floors

end
end GRHReadable
end
