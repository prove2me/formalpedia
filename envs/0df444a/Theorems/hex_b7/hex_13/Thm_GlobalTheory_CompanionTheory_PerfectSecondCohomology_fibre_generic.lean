-- Prove2me | Theorems.hex_b7.hex_13.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_fibre_generic
-- name    : GlobalTheory.CompanionTheory.PerfectSecondCohomology.fibre_generic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:26:30.748632+00:00
-- url     : https://prove2.me/theorems/b7133760-a66c-42d3-8bfc-43b2c7d90ca5
-- title:
--   Perfect Second Cohomology: fibre generic
-- statement:
--   The Perfect Second Cohomology construction uses the fibre generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L225-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L225-L245

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R k : Type} [CommRing R] [CommRing k] [Algebra R k]
  {D₀ D₁ D₂ E₀ E₁ E₂ Hh Hh' X : Type}
  [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
  [AddCommGroup E₀] [Module k E₀] [AddCommGroup E₁] [Module k E₁] [AddCommGroup E₂] [Module k E₂]
  [AddCommGroup Hh] [Module R Hh] [AddCommGroup Hh'] [Module k Hh'] [AddCommGroup X] [Module R X]

theorem GlobalTheory.CompanionTheory.PerfectSecondCohomology.fibre_generic {A₀ A₁ A₂ : Type} [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup A₂] [Module R A₂] (a : A₀ →ₗ[R] A₁) (b : A₁ →ₗ[R] A₂)
    (ψ : A₁ →ₗ[R] D₁) (ψ' : A₂ →ₗ[R] D₂) (d : D₀ →ₗ[R] D₁) (d' : D₁ →ₗ[R] D₂) (hψ : ψ' ∘ₗ b = d' ∘ₗ ψ)
    (δ : E₀ →ₗ[k] E₁) (δ' : E₁ →ₗ[k] E₂) {c₀ : D₀ → E₀} {c₁ : D₁ → E₁} {c₂ : D₂ → E₂}
    (e₀ : k ⊗[R] D₀ ≃ₗ[k] E₀) (e₁ : k ⊗[R] D₁ ≃ₗ[k] E₁) (e₂ : k ⊗[R] D₂ ≃ₗ[k] E₂)
    (he₀ : ∀ a, e₀ (1 ⊗ₜ a) = c₀ a) (he₁ : ∀ a, e₁ (1 ⊗ₜ a) = c₁ a) (he₂ : ∀ a, e₂ (1 ⊗ₜ a) = c₂ a)
    (hd : ∀ a, c₁ (d a) = δ (c₀ a)) (hd' : ∀ a, c₂ (d' a) = δ' (c₁ a))
    (Z : Submodule R D₁) (Z' : Submodule k E₁) (hZ' : ∀ w, δ' w = 0 → w ∈ Z')
    (mk : Z →ₗ[R] Hh) (mk' : Z' →ₗ[k] Hh') (hmk' : ∀ w : Z', mk' w = 0 → ∃ y, δ y = w.1)
    (hz : ∀ z ∈ Z, c₁ z ∈ Z') (Φ : k ⊗[R] Hh →ₗ[k] Hh') (hΦ : ∀ z : Z, Φ (1 ⊗ₜ mk z) = mk' ⟨c₁ z, hz z z.2⟩)
    (S : Submodule R A₁) (haS : LinearMap.range a ≤ S) (hSb : S ≤ LinearMap.ker b)
    (q : S →ₗ[R] Z) (hq : ∀ y, (q y).1 = ψ y.1)
    (hsurj : ∀ c : Hh', ∃ s : k ⊗[R] S, Φ ((mk ∘ₗ q).lTensor k s) = c)
    (hqk : ∀ x, b.lTensor k x = 0 → (∃ y, d.lTensor k y = ψ.lTensor k x) → ∃ y, a.lTensor k y = x)
    (x : k ⊗[R] A₁) (hx : b.lTensor k x = 0) : x ∈ LinearMap.range (S.subtype.lTensor k) := by sorry
