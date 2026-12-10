-- Prove2me | Theorems.hex_bc.hex_be.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_pointsOver_raisedOrdersAtZero_nonempty_of_fitsWindows
-- name    : GRHReadable.New.Lift.KummerChart.PairingSide.pointsOver_raisedOrdersAtZero_nonempty_of_fitsWindows
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:50:17.770463+00:00
-- url     : https://prove2.me/theorems/bcbe8909-9f2b-5ecb-b4c8-f89ed28016b1
-- title:
--   GRHReadable.New.Lift.KummerChart.PairingSide.pointsOver_raisedOrdersAtZero_nonempty_of_fitsWindows (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.Lift.KummerChart.JumpLattice.GRHReadable.New.Period.GRHReadable.New.Lift.KummerChart.PairingSide`, with `open GRHReadable`, `open _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Period _root_.Int _root_.Finset.Int`):
--
--   ```lean
--   lemma pointsOver_raisedOrdersAtZero_nonempty_of_fitsWindows {k : KummerChart Γ} {O : k.Coeffs}
--       {S : k.PairingSide O} {i : Letter} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
--       {b : Letter → ℕ} {ε : Letter → ℤˣ}
--       (hb_le : ∀ j : Letter, b j + W + η ≤ (p - 3) * a)
--       (hb_gap : ∀ j : Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
--       (h_window : ∀ j : Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j)) (s : ℕ)
--       (d : S.paramLattice) :
--       (S.pointsOver d i s (improvedOrders (raisedOrdersAtZero (-(a - s : ℕ)))
--         (raisedOrdersAtZero (2 * a + η)))
--         (raisedOrdersAtZero (2 * a + η))).Nonempty
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Period.GroupOverGp` (definitions bundle `GRHReadableT014` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Lift.KummerChart` and `GRHReadable.New.Lift.KummerChart.IsUnramified` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Lift.GalLattice` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.Lift.raisedOrdersAtZero`, `GRHReadable.New.Lift.KummerChart.Coeffs`, `GRHReadable.New.Lift.KummerChart.Letter`, `GRHReadable.New.Lift.KummerChart.JumpLattice.Ambient`, `GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders` and `GRHReadable.New.Lift.KummerChart.JumpLattice` (definitions bundle `GRHReadableT081` of this split); `GRHReadable.New.Lift.FitsWindows` (definitions bundle `GRHReadableT105` of this split); `GRHReadable.New.Lift.NoMultipleNear`, `GRHReadable.New.Lift.KummerChart.PairingSide` and `GRHReadable.New.Lift.KummerChart.PairingSide.extensionLattice` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Lift.KummerChart.PairingSide.pointsOver` (definitions bundle `GRHReadableT124` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Lift.KummerChart.PairingSide.relLength_constantAt_range_deepConstants_le` and `GRHReadable.New.Selmer.normLength_dualDefect_le_of_noMultipleNear` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_b8.Def_GRHReadableT124

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section FewLowJumps

namespace New.Lift.KummerChart.PairingSide

open _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Period _root_.Int _root_.Finset.Int

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]

lemma pointsOver_raisedOrdersAtZero_nonempty_of_fitsWindows {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} {i : Letter} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b : Letter → ℕ} {ε : Letter → ℤˣ}
    (hb_le : ∀ j : Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gap : ∀ j : Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j)) (s : ℕ)
    (d : S.paramLattice) :
    (S.pointsOver d i s (improvedOrders (raisedOrdersAtZero (-(a - s : ℕ)))
      (raisedOrdersAtZero (2 * a + η)))
      (raisedOrdersAtZero (2 * a + η))).Nonempty := by
  sorry

end New.Lift.KummerChart.PairingSide

end FewLowJumps
end GRHReadable
end
