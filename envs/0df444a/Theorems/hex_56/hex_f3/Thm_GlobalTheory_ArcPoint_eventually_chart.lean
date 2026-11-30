-- Prove2me | Theorems.hex_56.hex_f3.Thm_GlobalTheory_ArcPoint_eventually_chart
-- name    : GlobalTheory.ArcPoint.eventually_chart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:25:49.12026+00:00
-- url     : https://prove2.me/theorems/56f3eb83-5c4b-5fcc-a1b0-7227d7d7a540
-- title:
--   Arc Point: eventually chart
-- statement:
--   The Arc Point construction uses the eventually chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ChartCoordinatesHasSum.lean#L172-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ChartCoordinatesHasSum.lean#L172-L224

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Conv GlobalTheory.Points
open scoped LaurentSeries PowerSeries

theorem GlobalTheory.ArcPoint.eventually_chart {Z : Scheme.{0}} {F R : Type} [CommRing F] [CommRing R] [Algebra F R]
    [Algebra.FiniteType F R] (t : Z ⟶ Sp F) (k : Sp R ⟶ Z) [IsOpenImmersion k]
    (hk : k ≫ t = spMap (algebraMap F R)) (φ : R →+* ℂ⸨X⸩) (σ : F →+* ℂ)
    (hφ : ∀ x, φ (algebraMap F R x) = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (σ x)))
    (z : ℂ → (Sp ℂ ⟶ Z)) (hzt : ∀ᶠ w in upI, z w ≫ t = spMap σ)
    (hz : ∀ᶠ w in upI, ⊤ ≤ z w ⁻¹ᵁ k.opensRange)
    (hf : ∀ f : Γ(Z, k.opensRange), ∀ᶠ w in upI,
      (valR (spMap φ ≫ k) k.opensRange f, valR (z w) k.opensRange f) ∈ sumRing w) :
    ∀ᶠ w in upI, ∃ ψ : R →+* ℂ, spMap ψ ≫ k = z w ∧ (∀ x, ψ (algebraMap F R x) = σ x) ∧
      ∀ f, (φ f, ψ f) ∈ sumRing w := by sorry
