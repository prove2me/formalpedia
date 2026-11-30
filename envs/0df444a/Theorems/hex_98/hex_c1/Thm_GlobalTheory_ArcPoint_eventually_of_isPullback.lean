-- Prove2me | Theorems.hex_98.hex_c1.Thm_GlobalTheory_ArcPoint_eventually_of_isPullback
-- name    : GlobalTheory.ArcPoint.eventually_of_isPullback
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:25:52.338366+00:00
-- url     : https://prove2.me/theorems/98c17232-1f06-583d-b449-d2dbf360b6b5
-- title:
--   Arc Point: eventually of is Pullback
-- statement:
--   The Arc Point construction uses the eventually of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ChartCoordinatesHasSum.lean#L117-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ChartCoordinatesHasSum.lean#L117-L170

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

theorem GlobalTheory.ArcPoint.eventually_of_isPullback {Y Z : Scheme.{0}} {O F : Type} [CommRing O] [CommRing F]
    {β : O →+* F} {g : Z ⟶ Y} {s : Y ⟶ Sp O} {t : Z ⟶ Sp F} (H : IsPullback g t s (spMap β))
    (y : Sp ℂ⸨X⸩ ⟶ Z) (z : ℂ → (Sp ℂ ⟶ Z)) (σ : F →+* ℂ) (τ : F →+* ℂ⸨X⸩)
    (hτ : ∀ x, τ x = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (σ x)))
    (hyt : y ≫ t = spMap τ) (hzt : ∀ᶠ w in upI, z w ≫ t = spMap σ)
    {U : Y.Opens} (hU : IsAffineOpen U) (hy : ⊤ ≤ (y ≫ g) ⁻¹ᵁ U)
    (hz : ∀ᶠ w in upI, ⊤ ≤ (z w ≫ g) ⁻¹ᵁ U)
    (hf : ∀ f : Γ(Y, U), ∀ᶠ w in upI, (valR (y ≫ g) U f, valR (z w ≫ g) U f) ∈ sumRing w)
    {V : Z.Opens} (hV : ⊤ ≤ y ⁻¹ᵁ V) :
    (∀ᶠ w in upI, ⊤ ≤ z w ⁻¹ᵁ V) ∧
      ∀ f : Γ(Z, V), ∀ᶠ w in upI, (valR y V f, valR (z w) V f) ∈ sumRing w := by sorry
