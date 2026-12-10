-- Prove2me | Theorems.hex_5f.hex_cd.Thm_GRHReadable_New_Selmer_normLength_dualDefect_le_of_noMultipleNear
-- name    : GRHReadable.New.Selmer.normLength_dualDefect_le_of_noMultipleNear
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:09:03.148653+00:00
-- url     : https://prove2.me/theorems/5fcd0571-27cb-57b3-a231-f7d8a11e32e4
-- title:
--   GRHReadable.New.Selmer.normLength_dualDefect_le_of_noMultipleNear: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finite.GRHReadable.Finset.GRHReadable.Nat.GRHReadable.New.GRHReadable.New.Lift.GRHReadable.New.Period.GRHReadable.New.Period.crysCocycles.GRHReadable.Set.GRHReadable.Set.Finite.GRHReadable.TensorProduct.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.New.Lift _root_.GRHReadable.Nat _root_.Nat _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Period _root_.Real`):
--
--   ```lean
--   lemma New.Selmer.normLength_dualDefect_le_of_noMultipleNear {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
--       [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ} {Q m h μ G b δ η W v K : ℕ}
--       {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} (h_sizes : CrystallineSizes Q m h G b δ η W)
--       {k : KummerChart Γ} (h_un : k.IsUnramified) (h_seven : 7 ≤ ℓ)
--       (h_index : k.f = Γ.overGp.toGp.range.index) (ζ : k.LetterRoot O)
--       (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
--       {T : k.Letter → Prop} [DecidablePred T] {s : k.Letter → ℤˣ}
--       (hU : ∀ i : k.Letter,
--         FitsWindows η (-s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U i))
--       (hU' : ∀ i : k.Letter,
--         FitsWindows η (s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U' i))
--       (h_jumps : HasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Icc (-η : ℤ) 0)
--       (h_loss : 2 * b < ℓ * (v + 1)) (hv : v < h ^ 3) (hK : 2 * v < K * Q + Q)
--       (h_gap : ∀ i : k.Letter,
--         NoMultipleNear ℓ (6 * (2 * (v + 1) + η + W)) (if T i then b + δ else G + δ : ℕ))
--       {y : NNReal} (hy : (10 ^ 5 * (finrank O L * (K * m) + μ * v) : ℕ) ≤ y) :
--       O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Gp` and `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions` and `GRHReadable.New.Lift.Chart` (definitions bundle `GRHReadableT007` of this split); `GRHReadable.New.Period.GroupOverGp` and `GRHReadable.New.Period.OverGp` (definitions bundle `GRHReadableT014` of this split); `GRHReadable.New.CoeffRing` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Lift.KummerChart` and `GRHReadable.New.Lift.KummerChart.IsUnramified` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Lift.GalLattice` and `GRHReadable.New.Lift.InClass` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.CoeffRing.normLength` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Lift.KummerChart.Letter` and `GRHReadable.New.Lift.KummerChart.LetterRoot` (definitions bundle `GRHReadableT081` of this split); `GRHReadable.New.Lift.dualDefect` (definitions bundle `GRHReadableT089` of this split); `GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.Lift.FitsWindows` (definitions bundle `GRHReadableT105` of this split); `GRHReadable.New.Lift.NoMultipleNear` and `GRHReadable.New.Lift.KummerChart.letterJumps` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Selmer.CrystallineSizes` and `GRHReadable.New.Selmer.HasFewLowJumps` (definitions bundle `GRHReadableT167` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.summand_defect_le_at_place` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_df.hex_80.Def_GRHReadableT167

section

attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Set.Finite end GRHReadable.Set.Finite
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Selmer

export Lift (InClass)

open _root_.GRHReadable.New.Lift _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.crysCocycles _root_.Module _root_.GRHReadable.Set _root_.Set _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.DFunLike _root_.Submodule _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.GRHReadable.Set.Finite _root_.Set.Finite _root_.GRHReadable.TensorProduct _root_.TensorProduct

end New.Selmer

section CrystallineBound

open _root_.GRHReadable.New _root_.GRHReadable.New.Lift _root_.GRHReadable.Nat _root_.Nat _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Period _root_.Real

lemma New.Selmer.normLength_dualDefect_le_of_noMultipleNear {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ} {Q m h μ G b δ η W v K : ℕ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} (h_sizes : CrystallineSizes Q m h G b δ η W)
    {k : KummerChart Γ} (h_un : k.IsUnramified) (h_seven : 7 ≤ ℓ)
    (h_index : k.f = Γ.overGp.toGp.range.index) (ζ : k.LetterRoot O)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    {T : k.Letter → Prop} [DecidablePred T] {s : k.Letter → ℤˣ}
    (hU : ∀ i : k.Letter,
      FitsWindows η (-s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U' i))
    (h_jumps : HasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ * (v + 1)) (hv : v < h ^ 3) (hK : 2 * v < K * Q + Q)
    (h_gap : ∀ i : k.Letter,
      NoMultipleNear ℓ (6 * (2 * (v + 1) + η + W)) (if T i then b + δ else G + δ : ℕ))
    {y : NNReal} (hy : (10 ^ 5 * (finrank O L * (K * m) + μ * v) : ℕ) ≤ y) :
    O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y := by
  sorry

end CrystallineBound
end GRHReadable
end
