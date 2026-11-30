-- Prove2me | Theorems.hex_a7.hex_f6.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_lTensor_liftQ_injective
-- name    : GlobalTheory.CompanionTheory.PerfectSecondCohomology.lTensor_liftQ_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:06:11.124339+00:00
-- url     : https://prove2.me/theorems/a7f69f2a-d013-5a57-bb29-9c4270c61349
-- title:
--   Perfect Second Cohomology: l Tensor lift Q injective
-- statement:
--   The Perfect Second Cohomology construction uses the l Tensor lift Q injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L44-L54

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

theorem GlobalTheory.CompanionTheory.PerfectSecondCohomology.lTensor_liftQ_injective (b : A₁ →ₗ[R] A₂) (S : Submodule R A₁) (hSb : S ≤ LinearMap.ker b)
    (h : ∀ x, b.lTensor k x = 0 → x ∈ LinearMap.range (S.subtype.lTensor k)) :
    Function.Injective ((S.liftQ b hSb).lTensor k) := by sorry
