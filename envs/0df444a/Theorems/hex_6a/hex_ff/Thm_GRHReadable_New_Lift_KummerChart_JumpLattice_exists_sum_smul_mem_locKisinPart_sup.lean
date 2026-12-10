-- Prove2me | Theorems.hex_6a.hex_ff.Thm_GRHReadable_New_Lift_KummerChart_JumpLattice_exists_sum_smul_mem_locKisinPart_sup
-- name    : GRHReadable.New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:45:38.495815+00:00
-- url     : https://prove2.me/theorems/6aff1230-1e1f-515e-ba76-f17c28b4e740
-- title:
--   GRHReadable.New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.Lift.FrobGroup.GRHReadable.New.Period.GRHReadable.New.Lift.KummerChart.JumpLattice`, with `open GRHReadable`, `open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.IsDiscreteValuationRing _root_.Algebra`):
--
--   ```lean
--   lemma exists_sum_smul_mem_locKisinPart_sup (o : ℕ → ℤ → ℤ) (h_unram : k.IsUnramified) {u : ℤ}
--       {n : ℕ} (b : ℕ) (l : k.Letter) (hn : L.jumpMultiplicity (l.stepBack b) u ≤ n)
--       (h_lt_lower : ∀ v ∈ L.jumpSet (l.stepBack b), v < u → o b u < o b v)
--       (x : Fin (k.f * n + 1) → L.kisinLoc)
--       (hx : ∀ j : Fin (k.f * n + 1), (x j : L.Ambient) ∈ L.withOrders l o) :
--       ∃ (c : Fin (k.f * n + 1) → ℤ_[p]) (j₀ : Fin (k.f * n + 1)),
--
--         c j₀ = 1 ∧
--
--         ∑ j : Fin (k.f * n + 1), c j • x j ∈
--           locKisinPart (L.withOrders l (raiseOrdersAt o 0)) ⊔
--             locKisinPart (L.withOrders l (raiseOrder o b u))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.ThePrime`, `GRHReadable.New.Period.Ainf`, `GRHReadable.New.Period.OFlat` and `GRHReadable.New.Period.WittCFlat` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Lift.WittFq`, `GRHReadable.New.Lift.flatFq`, `GRHReadable.New.Lift.instAlgebraWittFqAinf`, `GRHReadable.New.Period.instAlgebraPadicIntWittVector_solutions`, `GRHReadable.New.Lift.Chart.S` and `GRHReadable.New.Lift.Chart` (definitions bundle `GRHReadableT007` of this split); `GRHReadable.New.Period.GroupOverGp`, `GRHReadable.New.Period.instAlgebraAinfWittCFlat` and `GRHReadable.New.Period.instIsScalarTowerPadicIntWittVector_solutions` (definitions bundle `GRHReadableT014` of this split); `GRHReadable.New.Period.overZp` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat` and `GRHReadable.New.Lift.DiagTensor.instModule` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Lift.KummerChart` and `GRHReadable.New.Lift.KummerChart.IsUnramified` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Lift` (definitions bundle `GRHReadableT059` of this split); `GRHReadable.New.Lift.GalLattice` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat`, `GRHReadable.New.Lift.KummerChart.Coeffs`, `GRHReadable.New.Lift.KummerChart.JumpLattice`, `GRHReadable.New.Lift.KummerChart.Letter`, `GRHReadable.New.Lift.KummerChart.JumpLattice.Ambient`, `GRHReadable.New.Lift.KummerChart.JumpLattice.raiseOrder`, `GRHReadable.New.Lift.KummerChart.JumpLattice.raiseOrdersAt` and `GRHReadable.New.Lift.KummerChart.Letter.stepBack` (definitions bundle `GRHReadableT081` of this split); `GRHReadable.New.Lift.KummerChart.JumpLattice.jumpMultiplicity` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc`, `GRHReadable.New.Lift.KummerChart.JumpLattice.kisinLoc`, `GRHReadable.New.Lift.KummerChart.JumpLattice.locKisinPart` and `GRHReadable.New.Lift.KummerChart.JumpLattice.withOrders` (definitions bundle `GRHReadableT124` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Lift.KummerChart.PairingSide.relLength_deepConstants_add_one_le` and `GRHReadable.New.Lift.KummerChart.PairingSide.relLength_deepConstants_raiseOrder_le` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_b8.Def_GRHReadableT124

section

attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Lift.KummerChart.JumpLattice

section OneStepGain

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.IsDiscreteValuationRing _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

lemma exists_sum_smul_mem_locKisinPart_sup (o : ℕ → ℤ → ℤ) (h_unram : k.IsUnramified) {u : ℤ}
    {n : ℕ} (b : ℕ) (l : k.Letter) (hn : L.jumpMultiplicity (l.stepBack b) u ≤ n)
    (h_lt_lower : ∀ v ∈ L.jumpSet (l.stepBack b), v < u → o b u < o b v)
    (x : Fin (k.f * n + 1) → L.kisinLoc)
    (hx : ∀ j : Fin (k.f * n + 1), (x j : L.Ambient) ∈ L.withOrders l o) :
    ∃ (c : Fin (k.f * n + 1) → ℤ_[p]) (j₀ : Fin (k.f * n + 1)),

      c j₀ = 1 ∧

      ∑ j : Fin (k.f * n + 1), c j • x j ∈
        locKisinPart (L.withOrders l (raiseOrdersAt o 0)) ⊔
          locKisinPart (L.withOrders l (raiseOrder o b u)) := by
  sorry

end OneStepGain

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end
