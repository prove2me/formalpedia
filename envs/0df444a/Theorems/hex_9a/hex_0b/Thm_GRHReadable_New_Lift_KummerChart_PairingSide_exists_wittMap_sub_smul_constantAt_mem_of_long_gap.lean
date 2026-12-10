-- Prove2me | Theorems.hex_9a.hex_0b.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_exists_wittMap_sub_smul_constantAt_mem_of_long_gap
-- name    : GRHReadable.New.Lift.KummerChart.PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:48:39.584039+00:00
-- url     : https://prove2.me/theorems/9a0b47cf-c2f0-54e7-9440-c669f98fda4f
-- title:
--   GRHReadable.New.Lift.KummerChart.PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.Lift.KummerChart.JumpLattice.GRHReadable.New.Period.GRHReadable.Polynomial.GRHReadable.New.Lift.KummerChart`, with `open GRHReadable`, `open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.algebraMap`):
--
--   ```lean
--   lemma PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap {l A s g δ N : ℕ}
--       {i : k.Letter} {S : PairingSide O} (hl : 0 < l) (hk : k.IsUnramified) (h_three : 3 ≤ p ^ l)
--       (h_depth : A ≤ p ^ l * δ) (h_kill : S.KillsCokernel i 0 s)
--       (h_jumps : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), u ≤ g)
--       (hN : s + g * ∑ a ∈ range l, p ^ a = N) (h_long : N < A) (c : S.paramLattice) :
--       ∃ ξ ∈ S.extensionLattice.constantsModE l A i,
--         ξ ∈ S.extensionLattice.withOrders i (shiftedStdOrders l fun u : ℤ ↦ if u < -N then A else 0) ∧
--         S.projTrivial.wittMap ξ - p ^ (4 * δ) • S.constantAt i c ∈
--           S.trivialLattice.withOrders i (shiftedStdOrders l fun _ : ℤ ↦ A)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.ThePrime`, `GRHReadable.New.Period.Ainf`, `GRHReadable.New.Period.OFlat` and `GRHReadable.New.Period.WittCFlat` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Period.GroupOverGp` and `GRHReadable.New.Period.instAlgebraAinfWittCFlat` (definitions bundle `GRHReadableT014` of this split); `GRHReadable.New.Period.overZp` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.Lift.DiagTensor.instModule` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Lift.KummerChart` and `GRHReadable.New.Lift.KummerChart.IsUnramified` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Lift` (definitions bundle `GRHReadableT059` of this split); `GRHReadable.New.Lift.GalLattice` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat`, `GRHReadable.New.Lift.KummerChart.Coeffs`, `GRHReadable.New.Lift.KummerChart.JumpLattice`, `GRHReadable.New.Lift.KummerChart.Letter`, `GRHReadable.New.Lift.KummerChart.JumpLattice.Ambient`, `GRHReadable.New.Lift.KummerChart.Letter.stepBack` and `GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap` (definitions bundle `GRHReadableT081` of this split); `GRHReadable.New.Lift.KummerChart.PairingSide`, `GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedStdOrders` and `GRHReadable.New.Lift.KummerChart.PairingSide.extensionLattice` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Lift.KummerChart.JumpLattice.constantsModE`, `GRHReadable.New.Lift.KummerChart.JumpLattice.withOrders`, `GRHReadable.New.Lift.KummerChart.PairingSide.KillsCokernel`, `GRHReadable.New.Lift.KummerChart.PairingSide.constantAt`, `GRHReadable.New.Lift.KummerChart.PairingSide.projTrivial` and `GRHReadable.New.Lift.KummerChart.PairingSide.trivialLattice` (definitions bundle `GRHReadableT124` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_b8.Def_GRHReadableT124

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Lift.KummerChart

section LongGap

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.algebraMap

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

lemma PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap {l A s g δ N : ℕ}
    {i : k.Letter} {S : PairingSide O} (hl : 0 < l) (hk : k.IsUnramified) (h_three : 3 ≤ p ^ l)
    (h_depth : A ≤ p ^ l * δ) (h_kill : S.KillsCokernel i 0 s)
    (h_jumps : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), u ≤ g)
    (hN : s + g * ∑ a ∈ range l, p ^ a = N) (h_long : N < A) (c : S.paramLattice) :
    ∃ ξ ∈ S.extensionLattice.constantsModE l A i,
      ξ ∈ S.extensionLattice.withOrders i (shiftedStdOrders l fun u : ℤ ↦ if u < -N then A else 0) ∧
      S.projTrivial.wittMap ξ - p ^ (4 * δ) • S.constantAt i c ∈
        S.trivialLattice.withOrders i (shiftedStdOrders l fun _ : ℤ ↦ A) := by
  sorry

end LongGap

end New.Lift.KummerChart
end GRHReadable
end
