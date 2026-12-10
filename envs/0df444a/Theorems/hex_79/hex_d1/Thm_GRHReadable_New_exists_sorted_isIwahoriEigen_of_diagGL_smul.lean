-- Prove2me | Theorems.hex_79.hex_d1.Thm_GRHReadable_New_exists_sorted_isIwahoriEigen_of_diagGL_smul
-- name    : GRHReadable.New.exists_sorted_isIwahoriEigen_of_diagGL_smul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:28:54.320563+00:00
-- url     : https://prove2.me/theorems/79d17d8a-a68a-5a7c-97b3-d4b61d8ec966
-- title:
--   GRHReadable.New.exists_sorted_isIwahoriEigen_of_diagGL_smul: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Matrix.GRHReadable.New`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.Equiv _root_.Module _root_.Matrix.Module _root_.Units _root_.Pi _root_.Submodule _root_.ComplexOrder _root_.Submonoid.LocalizationMap _root_.Filter.Germ`):
--
--   ```lean
--   lemma exists_sorted_isIwahoriEigen_of_diagGL_smul (hϖ : v ϖ.val = exp (-1))
--       (hx : x ∈ levelSpace ρ.ρ proIwahori)
--       (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
--       (hP : ∀ σ : Perm (Fin N),
--         (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) →
--         ∃ c : ℂ, ρ (permGL σ) x = c • x)
--       {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
--       [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))] (hx_ne : x ≠ 0) :
--       ∃ θ : Fin N → Fˣ →* ℂˣ,
--         (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l x ≠ 0) ∧
--         (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → θ i ε = τ (mulSingle i ε)) ∧
--         ∃ σ : Perm (Fin N), Antitone ((fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∘ σ) ∧
--           ∃ y ∈ cyclicSpan ρ.ρ x, IsIwahoriEigen ρ (torusChar (θ ∘ σ)) y
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.diagGL`, `GRHReadable.New.intGL` and `GRHReadable.New.levelSpace` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.IsSmoothRep` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.IsUnitary` (definitions bundle `GRHReadableT019` of this split); `GRHReadable.New.permGL` and `GRHReadable.New.torusChar` (definitions bundle `GRHReadableT024` of this split); `GRHReadable.New.proIwahori` (definitions bundle `GRHReadableT033` of this split); `GRHReadable.New.IsExponent` and `GRHReadable.New.IsIwahoriEigen` (definitions bundle `GRHReadableT059` of this split); `GRHReadable.New.cyclicSpan` (definitions bundle `GRHReadableT068` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Patching.BaseLevel.map_aevalHecke_valMinAbs_mul_tameTrace`, `GRHReadable.New.Patching.BaseLevel.weightedSum_indDet_mul_tameTrace` and `GRHReadable.New.exists_sorted_of_detChar` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_1a.hex_fd.Def_GRHReadableT059
import Definitions.hex_20.hex_53.Def_GRHReadableT068

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section SortedExponents

open _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.Equiv _root_.Module _root_.Matrix.Module _root_.Units _root_.Pi _root_.Submodule _root_.ComplexOrder _root_.Submonoid.LocalizationMap _root_.Filter.Germ

namespace New

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}
  {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ]
  {ϖ : Fˣ} {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {x : ρ} {τ : (Fin N → Fˣ) → ℂ}

variable [CompactSpace 𝒪[F]]

attribute [local simp] WithZero.exp_neg

lemma exists_sorted_isIwahoriEigen_of_diagGL_smul (hϖ : v ϖ.val = exp (-1))
    (hx : x ∈ levelSpace ρ.ρ proIwahori)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (hP : ∀ σ : Perm (Fin N),
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) →
      ∃ c : ℂ, ρ (permGL σ) x = c • x)
    {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
    [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))] (hx_ne : x ≠ 0) :
    ∃ θ : Fin N → Fˣ →* ℂˣ,
      (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l x ≠ 0) ∧
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → θ i ε = τ (mulSingle i ε)) ∧
      ∃ σ : Perm (Fin N), Antitone ((fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∘ σ) ∧
        ∃ y ∈ cyclicSpan ρ.ρ x, IsIwahoriEigen ρ (torusChar (θ ∘ σ)) y := by
  sorry

end New

end SortedExponents

end GRHReadable
end
