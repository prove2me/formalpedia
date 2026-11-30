-- Prove2me | Theorems.hex_7c.hex_2e.Thm_GlobalTheory_TorsionZero_chart_algebra
-- name    : GlobalTheory.TorsionZero.chart_algebra
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:58:38.079812+00:00
-- url     : https://prove2.me/theorems/7c2ecc51-4b6a-4f97-bb13-2a090af7d76e
-- title:
--   Torsion Zero: chart algebra
-- statement:
--   The Torsion Zero construction uses the chart algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/CardZerosOnTorsionCosetLe.lean#L23-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/CardZerosOnTorsionCosetLe.lean#L23-L52

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
open MvPolynomial
variable {K R C E σ : Type} [Field K] [CommRing R] [Algebra K R] [CommRing C] [Algebra K C]
  [CommRing E] [Algebra K E]

theorem GlobalTheory.TorsionZero.chart_algebra [IsDomain E] (𝒜 : ℕ → Submodule K R) [SetLike.GradedMonoid 𝒜] {N : ℕ}
    {x : σ → R} (hx : ∀ j, x j ∈ 𝒜 N) (θ : R →ₐ[K] E) (l : C →ₐ[K] E) (r : σ → C) (i : σ)
    (hθ : ∀ e, ∀ y ∈ 𝒜 e, ∀ y' ∈ 𝒜 e, θ y = θ y' → y = y') (hl : Function.Injective l)
    (hr : Function.Surjective (aeval r : MvPolynomial σ K →ₐ[K] C))
    (hxr : ∀ j, θ (x j) = l (r j) * θ (x i)) (hi : θ (x i) ≠ 0)
    (hq : ∀ e, ∀ y ∈ 𝒜 (N * e), ∃ f, θ y = l f * θ (x i) ^ e) :
    r i = 1 ∧ (∀ n (G : MvPolynomial σ K), G.IsHomogeneous n → (aeval x G = 0 ↔ aeval r G = 0)) ∧
      ∀ e, ∀ y ∈ 𝒜 (N * e), ∃ (n : ℕ) (G : MvPolynomial σ K),
        G.IsHomogeneous (n + e) ∧ y * x i ^ n = aeval x G := by sorry
