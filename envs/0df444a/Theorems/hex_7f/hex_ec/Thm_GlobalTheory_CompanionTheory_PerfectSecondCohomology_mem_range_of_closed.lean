-- Prove2me | Theorems.hex_7f.hex_ec.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_mem_range_of_closed
-- name    : GlobalTheory.CompanionTheory.PerfectSecondCohomology.mem_range_of_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:06:08.817434+00:00
-- url     : https://prove2.me/theorems/7fec2313-2908-56b1-b2dc-a008e761d171
-- title:
--   Perfect Second Cohomology: mem range of closed
-- statement:
--   The Perfect Second Cohomology construction uses the mem range of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L22-L42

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
variable {R : Type} [CommRing R] {A₀ A₁ A₂ D₀ D₁ D₂ : Type}
  [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
  (k : Type) [AddCommGroup k] [Module R k]

theorem GlobalTheory.CompanionTheory.PerfectSecondCohomology.mem_range_of_closed (a : A₀ →ₗ[R] A₁) (b : A₁ →ₗ[R] A₂) (d : D₀ →ₗ[R] D₁) (d' : D₁ →ₗ[R] D₂)
    (ψ : A₁ →ₗ[R] D₁) (ψ' : A₂ →ₗ[R] D₂) (hψ : ψ' ∘ₗ b = d' ∘ₗ ψ) (S : Submodule R A₁)
    (haS : LinearMap.range a ≤ S) (hSb : S ≤ LinearMap.ker b)
    (hq : ∀ x, b.lTensor k x = 0 → (∃ y, d.lTensor k y = ψ.lTensor k x) → ∃ y, a.lTensor k y = x)
    (hs : ∀ z, d'.lTensor k z = 0 → ∃ (s : k ⊗[R] S) (y : k ⊗[R] D₀),
      ψ.lTensor k (S.subtype.lTensor k s) - z = d.lTensor k y)
    (x : k ⊗[R] A₁) (hx : b.lTensor k x = 0) : x ∈ LinearMap.range (S.subtype.lTensor k) := by sorry
