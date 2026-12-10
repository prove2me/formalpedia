-- Prove2me | Theorems.hex_ce.hex_47.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_mem_liftIdeal_of_mul_eq_mul_smul_sub
-- name    : GRHReadable.New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_mul_eq_mul_smul_sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:49:08.121989+00:00
-- url     : https://prove2.me/theorems/ce47fcd4-a3b2-50d2-a29f-c0e00448bc67
-- title:
--   GRHReadable.New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_mul_eq_mul_smul_sub: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Ideal.GRHReadable.New.Lift.FrobGroup.GRHReadable.New.Lift.KummerChart.JumpLattice.GRHReadable.New.Period.GRHReadable.New.Lift.KummerChart.PairingSide`, with `open GRHReadable`, `open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Lift.KummerChart.JumpLattice`):
--
--   ```lean
--   lemma mem_liftIdeal_of_mul_eq_mul_smul_sub {S : PairingSide O} {r l : ℕ} {i : Letter} {f : k.S}
--       {d s : Ainf} (α : Ainf) (g : k.galMonoid) (hd : IsSMulRegular S.trivialLattice.Ambient d)
--       (h_dvd : ∀ t : k.S, d ∣ g • t - t)
--       (h_div_orders : ∀ x ∈ S.extensionLattice.stdOrdersPart l i,
--         ∃ y ∈ S.extensionLattice.withOrders i (stdOrders l), d • y = g • x - x)
--       (hf : (f : Ainf) ∈ S.liftIdeal r l i) (h_eq : d * s = α * (g • f - f)) :
--       s ∈ S.liftIdeal r l i
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.ThePrime`, `GRHReadable.New.wittAction`, `GRHReadable.New.Period.Ainf`, `GRHReadable.New.Period.OFlat` and `GRHReadable.New.Period.WittCFlat` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Lift.WittFq`, `GRHReadable.New.Lift.instAlgebraWittFqAinf`, `GRHReadable.New.Lift.Chart.S` and `GRHReadable.New.Lift.Chart` (definitions bundle `GRHReadableT007` of this split); `GRHReadable.New.Period.GroupOverGp` and `GRHReadable.New.Period.instAlgebraAinfWittCFlat` (definitions bundle `GRHReadableT014` of this split); `GRHReadable.New.Period.overZp` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.Lift.FrobGroup`, `GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat`, `GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup` and `GRHReadable.New.Lift.DiagTensor.instModule` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Lift.KummerChart` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Lift` (definitions bundle `GRHReadableT059` of this split); `GRHReadable.New.Lift.GalLattice` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat`, `GRHReadable.New.Lift.KummerChart.Coeffs`, `GRHReadable.New.Lift.KummerChart.JumpLattice`, `GRHReadable.New.Lift.KummerChart.Letter`, `GRHReadable.New.Lift.KummerChart.stdOrders` and `GRHReadable.New.Lift.KummerChart.JumpLattice.Ambient` (definitions bundle `GRHReadableT081` of this split); `GRHReadable.New.Lift.KummerChart.galMonoid` (definitions bundle `GRHReadableT089` of this split); `GRHReadable.New.Lift.KummerChart.PairingSide` and `GRHReadable.New.Lift.KummerChart.PairingSide.extensionLattice` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Lift.KummerChart.JumpLattice.stdOrdersPart`, `GRHReadable.New.Lift.KummerChart.JumpLattice.withOrders`, `GRHReadable.New.Lift.KummerChart.PairingSide.liftIdeal` and `GRHReadable.New.Lift.KummerChart.PairingSide.trivialLattice` (definitions bundle `GRHReadableT124` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Lift.KummerChart.PairingSide.isSafeMoveFst_of_negativeWindowDepth`, `GRHReadable.New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut`, `GRHReadable.New.Lift.KummerChart.PairingSide.mem_liftIdeal_zero_of_mem_liftIdeal_one_letterFrob`, `GRHReadable.New.Lift.KummerChart.PairingSide.pointsOver_raisedOrdersAtZero_nonempty_of_fitsWindows`, `GRHReadable.New.Lift.KummerChart.hasCupExponent_sparse_thick`, `GRHReadable.New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le`, `GRHReadable.New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType` and `GRHReadable.New.Selmer.normLength_dualDefect_le_of_noMultipleNear` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_b8.Def_GRHReadableT124

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Lift.KummerChart.JumpLattice

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}

namespace PairingSide

lemma mem_liftIdeal_of_mul_eq_mul_smul_sub {S : PairingSide O} {r l : ℕ} {i : Letter} {f : k.S}
    {d s : Ainf} (α : Ainf) (g : k.galMonoid) (hd : IsSMulRegular S.trivialLattice.Ambient d)
    (h_dvd : ∀ t : k.S, d ∣ g • t - t)
    (h_div_orders : ∀ x ∈ S.extensionLattice.stdOrdersPart l i,
      ∃ y ∈ S.extensionLattice.withOrders i (stdOrders l), d • y = g • x - x)
    (hf : (f : Ainf) ∈ S.liftIdeal r l i) (h_eq : d * s = α * (g • f - f)) :
    s ∈ S.liftIdeal r l i := by
  sorry

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end
