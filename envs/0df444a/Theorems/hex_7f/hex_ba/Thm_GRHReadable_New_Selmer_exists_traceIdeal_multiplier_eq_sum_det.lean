-- Prove2me | Theorems.hex_7f.hex_ba.Thm_GRHReadable_New_Selmer_exists_traceIdeal_multiplier_eq_sum_det
-- name    : GRHReadable.New.Selmer.exists_traceIdeal_multiplier_eq_sum_det
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:10:15.39022+00:00
-- url     : https://prove2.me/theorems/7fbacafe-831a-5c16-b9bd-ce4735793854
-- title:
--   GRHReadable.New.Selmer.exists_traceIdeal_multiplier_eq_sum_det: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice`, `open _root_.Finsupp (linearCombination)`, `open _root_.MvPolynomial hiding X C aeval eval funext comap ext`):
--
--   ```lean
--   lemma exists_traceIdeal_multiplier_eq_sum_det [Fintype J] {r : Type} [Fintype r] [DecidableEq r]
--       {t : ℕ} [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) {𝓧 : Set Y} (ρ : 𝓧 → G →* Matrix r r O)
--       {ξ : Fin t → G →* O} (hξ₀ : ξ 0 = 1)
--       (hu_block : ∀ (x : 𝓧) (g : G),
--         u x g = reindex blockEquiv blockEquiv
--           (fromBlocks (ρ x g) 0 0 (diagonal fun e : Fin t ↦ ξ e g)))
--       (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε)
--       {ι : Type} [Fintype ι] [DecidableEq ι] {gen : ι → G} {z : G → ι → O}
--       (hz : AreCoordinates u gen z)
--       {γ a : G} {c₁ : O} {k q₀ : (MvPolynomial J O)[G]} (hkξ : ∀ e : Fin t, polyChar J (ξ e) k = 1)
--       (hkρ : ∀ x : 𝓧, polyAction J (ρ x) k = 0) {μ₀ : MvPolynomial J O}
--       (hq₀ : ∀ e : Fin t, polyChar J (ξ e) q₀ = if e = 0 then μ₀ else 0)
--       (B₀ : Matrix ι ι (MvPolynomial J O)[G])
--       (hB₀ : ∀ i : ι, B₀ i ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁))
--       {κ : Type} [Fintype κ] (wt : κ → MvPolynomial J O) (M : κ → Matrix ι ι (MvPolynomial J O)[G])
--       (hM : ∀ (i : κ) (j : ι), M i j ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁)) :
--       ∃ f : S,
--         (∀ ω : G →₀ O, (f : Y → MvPolynomial J L) * (fun x : Y ↦ MvPolynomial.C
--           (algebraMap O L (linearCombination O (fun g : G ↦ u x g - 1) ω).det)) ∈ 𝒥) ∧
--         ∀ x : 𝓧, (f : Y → MvPolynomial J L) x =
--           algebraMap (MvPolynomial J O) (MvPolynomial J L) (∑ i : κ, wt i * (μ₀ *
--             (Matrix.comp ι ι r r (MvPolynomial J O) (B₀.map (polyAction J (ρ x)))).det *
--               ∏ e : Fin t, ((M i).map (polyChar J (ξ e))).det))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Selmer.AreCoordinates`, `GRHReadable.New.Selmer.IsTraceIdeal`, `GRHReadable.New.Selmer.polyAction`, `GRHReadable.New.Selmer.polyChar`, `GRHReadable.New.Selmer.tiedNormaliser` and `GRHReadable.New.Selmer.tiedRows` (definitions bundle `GRHReadableT167` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_isCommonRibetElement_addVal_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_df.hex_80.Def_GRHReadableT167

section

attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice

open _root_.Finsupp (linearCombination)

open _root_.MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

section Steps

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}

lemma exists_traceIdeal_multiplier_eq_sum_det [Fintype J] {r : Type} [Fintype r] [DecidableEq r]
    {t : ℕ} [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) {𝓧 : Set Y} (ρ : 𝓧 → G →* Matrix r r O)
    {ξ : Fin t → G →* O} (hξ₀ : ξ 0 = 1)
    (hu_block : ∀ (x : 𝓧) (g : G),
      u x g = reindex blockEquiv blockEquiv
        (fromBlocks (ρ x g) 0 0 (diagonal fun e : Fin t ↦ ξ e g)))
    (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε)
    {ι : Type} [Fintype ι] [DecidableEq ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z)
    {γ a : G} {c₁ : O} {k q₀ : (MvPolynomial J O)[G]} (hkξ : ∀ e : Fin t, polyChar J (ξ e) k = 1)
    (hkρ : ∀ x : 𝓧, polyAction J (ρ x) k = 0) {μ₀ : MvPolynomial J O}
    (hq₀ : ∀ e : Fin t, polyChar J (ξ e) q₀ = if e = 0 then μ₀ else 0)
    (B₀ : Matrix ι ι (MvPolynomial J O)[G])
    (hB₀ : ∀ i : ι, B₀ i ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁))
    {κ : Type} [Fintype κ] (wt : κ → MvPolynomial J O) (M : κ → Matrix ι ι (MvPolynomial J O)[G])
    (hM : ∀ (i : κ) (j : ι), M i j ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁)) :
    ∃ f : S,
      (∀ ω : G →₀ O, (f : Y → MvPolynomial J L) * (fun x : Y ↦ MvPolynomial.C
        (algebraMap O L (linearCombination O (fun g : G ↦ u x g - 1) ω).det)) ∈ 𝒥) ∧
      ∀ x : 𝓧, (f : Y → MvPolynomial J L) x =
        algebraMap (MvPolynomial J O) (MvPolynomial J L) (∑ i : κ, wt i * (μ₀ *
          (Matrix.comp ι ι r r (MvPolynomial J O) (B₀.map (polyAction J (ρ x)))).det *
            ∏ e : Fin t, ((M i).map (polyChar J (ξ e))).det)) := by
  sorry

end Steps

end New.Selmer

end RibetFirstOrder
end GRHReadable
end
