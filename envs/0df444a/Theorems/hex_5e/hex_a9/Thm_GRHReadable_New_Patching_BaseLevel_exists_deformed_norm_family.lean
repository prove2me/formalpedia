-- Prove2me | Theorems.hex_5e.hex_a9.Thm_GRHReadable_New_Patching_BaseLevel_exists_deformed_norm_family
-- name    : GRHReadable.New.Patching.BaseLevel.exists_deformed_norm_family
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:19:56.917146+00:00
-- url     : https://prove2.me/theorems/5ea9868f-db5e-5dc1-be42-4f4119b8853f
-- title:
--   GRHReadable.New.Patching.BaseLevel.exists_deformed_norm_family: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Nat.GRHReadable.Polynomial.GRHReadable.New.Patching.BaseLevel`, with `open GRHReadable`, `open _root_.Pi _root_.Fintype _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Nat _root_.Nat _root_.Group _root_.Submodule _root_.ComplexOrder`, `open _root_.GRHReadable.Finset _root_.Finset in`):
--
--   ```lean
--   theorem exists_deformed_norm_family (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
--       (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
--       {H : J → EllAdicIntegers[X]} {t : ℕ} (ht : t ≠ 0) (δ' : D.heckeAlgebra Q.place)
--       (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] → δ'.val x ≠ 0 →
--         HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
--           (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
--       {R : Type*} [Ring R] {σ : D.integralEnd Q.place →+* R}
--       (hσ : IsReductionMod σ (ℓ ^ ν) (2 * (Fintype.card n)!)) :
--       ∃ 𝒩 Y : Finset J → D.integralEnd Q.place,
--         (∀ (s : D.heckeAlgebra Q.place) (S : Finset J), Commute (heckeAction s) (𝒩 S)) ∧
--         𝒩 ∅ = ∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)), D.residueRep Q g ∧
--         (∀ G ∈ tiedIdeal Q hN H,
--           σ (∑ S : Finset J, 𝒩 Sᶜ * heckeAction (G.coeff (∑ j ∈ S, .single j 1))) = 0) ∧
--         (∀ S : Finset J, σ ((c ^ 2 • heckeAction δ') ^ card J * 𝒩 S) =
--           σ (Y S * ∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g)) ∧
--         Y ∅ = (c ^ 2 • heckeAction δ') ^ card J
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.Gf`, `GRHReadable.New.ResField`, `GRHReadable.New.ThePrime`, `GRHReadable.New.instFiniteResField` and `GRHReadable.New.FinPlace.q` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType` and `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.WeylIndex`, `GRHReadable.New.inertiaGroup` and `GRHReadable.New.instIsAlgClosureΩOfCharZero` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.WeilData` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.instEmbeddedNumberFieldOfNumberFieldOfAlgebraΩ` (definitions bundle `GRHReadableT023` of this split); `GRHReadable.New.Weight` (definitions bundle `GRHReadableT061` of this split); `GRHReadable.New.FrobeniusDatum` (definitions bundle `GRHReadableT062` of this split); `GRHReadable.New.GalRep` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.IsPlaceOver.tameGenerator` and `GRHReadable.New.Patching.IsReductionMod` (definitions bundle `GRHReadableT075` of this split); `GRHReadable.New.Space.IsStd` and `GRHReadable.New.Space.forms` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Patching.HasRootChain` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Patching.BaseLevel`, `GRHReadable.New.Patching.EllAdicIntegers`, `GRHReadable.New.Patching.Isotypic`, `GRHReadable.New.Patching.TaylorWilesPlaces`, `GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex`, `GRHReadable.New.Patching.BaseLevel.Eigensystem`, `GRHReadable.New.Patching.BaseLevel.FormEnd` and `GRHReadable.New.Patching.BaseLevel.formsOfLevel` (definitions bundle `GRHReadableT128` of this split); `GRHReadable.New.Patching.BaseLevel.IsGalRepTwist`, `GRHReadable.New.Patching.BaseLevel.IsOffLevel`, `GRHReadable.New.Patching.BaseLevel.integralEnd`, `GRHReadable.New.Patching.BaseLevel.residueRep`, `GRHReadable.New.Patching.Isotypic.heckePolyAt` and `GRHReadable.New.Patching.TaylorWilesPlaces.place` (definitions bundle `GRHReadableT156` of this split); `GRHReadable.New.Patching.BaseLevel.heckeAction` and `GRHReadable.New.Patching.BaseLevel.heckeAlgebra` (definitions bundle `GRHReadableT185` of this split); `GRHReadable.New.Patching.BaseLevel.tiedIdeal` (definitions bundle `GRHReadableT188` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_9c.hex_ba.Def_GRHReadableT188

section

attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.Pi _root_.Fintype _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Nat _root_.Nat _root_.Group _root_.Submodule _root_.ComplexOrder

attribute [local instance low] Fintype.ofFinite

attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace New.Patching.BaseLevel

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) {N : Isotypic V κ → GalRep ℓ E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

set_option synthInstance.maxHeartbeats 200000

open _root_.GRHReadable.Finset _root_.Finset in
theorem exists_deformed_norm_family (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {H : J → EllAdicIntegers[X]} {t : ℕ} (ht : t ≠ 0) (δ' : D.heckeAlgebra Q.place)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] → δ'.val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    {R : Type*} [Ring R] {σ : D.integralEnd Q.place →+* R}
    (hσ : IsReductionMod σ (ℓ ^ ν) (2 * (Fintype.card n)!)) :
    ∃ 𝒩 Y : Finset J → D.integralEnd Q.place,
      (∀ (s : D.heckeAlgebra Q.place) (S : Finset J), Commute (heckeAction s) (𝒩 S)) ∧
      𝒩 ∅ = ∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)), D.residueRep Q g ∧
      (∀ G ∈ tiedIdeal Q hN H,
        σ (∑ S : Finset J, 𝒩 Sᶜ * heckeAction (G.coeff (∑ j ∈ S, .single j 1))) = 0) ∧
      (∀ S : Finset J, σ ((c ^ 2 • heckeAction δ') ^ card J * 𝒩 S) =
        σ (Y S * ∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g)) ∧
      Y ∅ = (c ^ 2 • heckeAction δ') ^ card J := by
  sorry

end New.Patching.BaseLevel
end GRHReadable
end
