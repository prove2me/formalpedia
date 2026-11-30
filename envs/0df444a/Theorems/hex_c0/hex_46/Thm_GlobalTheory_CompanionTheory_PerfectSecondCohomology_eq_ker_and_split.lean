-- Prove2me | Theorems.hex_c0.hex_46.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_eq_ker_and_split
-- name    : GlobalTheory.CompanionTheory.PerfectSecondCohomology.eq_ker_and_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:06:00.610174+00:00
-- url     : https://prove2.me/theorems/c046fdde-adc8-5c9f-87a2-6e4435a0a4a0
-- title:
--   Perfect Second Cohomology: eq ker and split
-- statement:
--   The Perfect Second Cohomology construction uses the eq ker and split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L62-L75

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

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
variable {R : Type} [CommRing R] {A₁ A₂ : Type} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]

theorem GlobalTheory.CompanionTheory.PerfectSecondCohomology.eq_ker_and_split [Module.Finite R A₁] [Module.Finite R A₂] [Module.Projective R A₂] (b : A₁ →ₗ[R] A₂)
    (S : Submodule R A₁) (hSb : S ≤ LinearMap.ker b)
    (h : ∀ (m : Ideal R) [m.IsMaximal] (x : m.ResidueField ⊗[R] A₁), b.lTensor m.ResidueField x = 0 →
      x ∈ LinearMap.range (S.subtype.lTensor m.ResidueField)) :
    S = LinearMap.ker b ∧ ∃ r : A₂ →ₗ[R] A₁ ⧸ S, r ∘ₗ S.liftQ b hSb = LinearMap.id := by sorry
