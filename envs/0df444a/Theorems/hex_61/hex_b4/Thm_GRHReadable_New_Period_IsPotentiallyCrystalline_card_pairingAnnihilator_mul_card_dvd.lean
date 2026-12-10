-- Prove2me | Theorems.hex_61.hex_b4.Thm_GRHReadable_New_Period_IsPotentiallyCrystalline_card_pairingAnnihilator_mul_card_dvd
-- name    : GRHReadable.New.Period.IsPotentiallyCrystalline.card_pairingAnnihilator_mul_card_dvd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:37:48.847381+00:00
-- url     : https://prove2.me/theorems/61b47da8-4061-5a96-8099-86ba60c799a7
-- title:
--   GRHReadable.New.Period.IsPotentiallyCrystalline.card_pairingAnnihilator_mul_card_dvd: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.AddSubgroup.GRHReadable.Function.GRHReadable.Nat.GRHReadable.New.IsLocalGalois.GRHReadable.New.Lift.GRHReadable.New.Lift.GalLattice.GRHReadable.New.Period.GRHReadable.New.Period.IsWeilPair.GRHReadable.New.Period.crysCocycles.GRHReadable.New.Selmer.GRHReadable.TensorProduct.GRHReadable.New`, with `open GRHReadable`, `open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.Module _root_.LE _root_.Submodule _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period.crysCocycles _root_.NeZero _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Multiset _root_.Topology _root_.GRHReadable.Nat _root_.Nat _root_.Multiset.Nat _root_.Algebra _root_.LinearMap _root_.IsDiscreteValuationRing _root_.PadicInt _root_.MulAction _root_.Equiv _root_.DFunLike _root_.GRHReadable.New.IsLocalGalois _root_.GRHReadable.New.Selmer`):
--
--   ```lean
--   lemma Period.IsPotentiallyCrystalline.card_pairingAnnihilator_mul_card_dvd
--       (hj : IsOpenEmbedding 𝒥.toGp) [IsLocalGalois Γ (fixedFieldOf 𝒥.toGp.range) (intQpBar ℓ)]
--       (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
--       (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
--       (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
--       {m : ℕ} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
--       (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
--       (hq_surj : Surjective q) (hq_ker : q.toAddMonoidHom.ker = pPowMultiples L m)
--       {r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ)}
--       (hr : ∀ (x : L') (y : L),
--         r x (q y) = zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b x y)))
--       (hr_surj : Surjective r) (hr_ker : r.ker = pPowMultiples L' m)
--       (Y : AddSubgroup (Z1 V.cartierDual.ρ)) :
--       Nat.card (pairingAnnihilator V.evalCup Y) * Nat.card Y ∣
--         ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.DiscreteModule`, `GRHReadable.New.Gp`, `GRHReadable.New.ThePrime` and `GRHReadable.New.intQpBar` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.DiscreteUnits` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.IsProGalois` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.Z1` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.IsLocalGalois`, `GRHReadable.New.fixedFieldOf` and `GRHReadable.New.instIsProGaloisAlgEquivOfIsGalois` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Period.OverGp` (definitions bundle `GRHReadableT014` of this split); `GRHReadable.New.unitsModule` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.isLocalGalois_padic` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.instDiscreteTopologyAddMonoidHom_solutions` and `GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions` (definitions bundle `GRHReadableT019` of this split); `GRHReadable.New.pairingAnnihilator` (definitions bundle `GRHReadableT021` of this split); `GRHReadable.New.QuotSpan` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.Period.IsPotentiallyCrystalline` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.DiscreteModule.cartierDual`, `GRHReadable.New.DiscreteModule.evalCup` and `GRHReadable.New.Period.χ` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Lift.GalLattice` and `GRHReadable.New.Period.pPowMultiples` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.Period.zmodPowToUnits` (definitions bundle `GRHReadableT089` of this split); `GRHReadable.New.instMulSemiringActionPadicAlgCl` (definitions bundle `GRHReadableT090` of this split); `GRHReadable.New.DiscreteModule.H2` (definitions bundle `GRHReadableT194` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.crystallineColength_le_sum_dualDefect` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_46.hex_88.Def_GRHReadableT089
import Definitions.hex_fa.hex_13.Def_GRHReadableT090

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.IsLocalGalois end GRHReadable.New.IsLocalGalois
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Lift.GalLattice end GRHReadable.New.Lift.GalLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsWeilPair end GRHReadable.New.Period.IsWeilPair
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Lift

section

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

end

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

end New.Lift

section CrystallineDuality

namespace New

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.Module _root_.LE _root_.Submodule _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period.crysCocycles _root_.NeZero _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Multiset _root_.Topology _root_.GRHReadable.Nat _root_.Nat _root_.Multiset.Nat _root_.Algebra _root_.LinearMap _root_.IsDiscreteValuationRing _root_.PadicInt _root_.MulAction _root_.Equiv _root_.DFunLike _root_.GRHReadable.New.IsLocalGalois _root_.GRHReadable.New.Selmer

variable {ℓ : ℕ} [ThePrime ℓ] {R Γ : Type} [CommRing R] [PadicIntegerRing R ℓ] [Group Γ]
  {L L' : GalLattice R Γ}

variable [TopologicalSpace Γ] [𝒥 : OverGp Γ ℓ]

attribute [local instance] GRHReadable.New.instMulSemiringActionPadicAlgCl
lemma Period.IsPotentiallyCrystalline.card_pairingAnnihilator_mul_card_dvd
    (hj : IsOpenEmbedding 𝒥.toGp) [IsLocalGalois Γ (fixedFieldOf 𝒥.toGp.range) (intQpBar ℓ)]
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_surj : Surjective q) (hq_ker : q.toAddMonoidHom.ker = pPowMultiples L m)
    {r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ)}
    (hr : ∀ (x : L') (y : L),
      r x (q y) = zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b x y)))
    (hr_surj : Surjective r) (hr_ker : r.ker = pPowMultiples L' m)
    (Y : AddSubgroup (Z1 V.cartierDual.ρ)) :
    Nat.card (pairingAnnihilator V.evalCup Y) * Nat.card Y ∣
      ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) := by
  sorry

end New

end CrystallineDuality

end
end GRHReadable
end
