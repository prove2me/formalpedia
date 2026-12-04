-- Prove2me | Theorems.hex_ad.hex_cd.Thm_GlobalTheory_AmbMetric_exists_bump
-- name    : GlobalTheory.AmbMetric.exists_bump
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:13:40.87034+00:00
-- url     : https://prove2.me/theorems/adcd275d-b5ad-57c6-abd6-8a2cc5b68727
-- title:
--   Amb Metric: exists bump
-- statement:
--   The Amb Metric construction uses the exists bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricPart.lean#L39-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricPart.lean#L39-L88

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_59.hex_1a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricPart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.AmbMetric
variable {k : Type} [CommRing k]

theorem GlobalTheory.AmbMetric.exists_bump {P : Scheme.{0}} {q : P ⟶ Sp k} {N : ℕ} {σ : k →+* ℂ} (R : AnRead q σ N)
    [T2Space (CxPts q σ)] (y : CxPts q σ) (W : Set (CxPts q σ)) (hW : IsOpen W) (hy : y ∈ W) :
    ∃ β : CxPts q σ → ℝ, (∀ z, CInfAt β z) ∧ (∀ z, 0 ≤ β z ∧ β z ≤ 1) ∧ tsupport β ⊆ W ∧
      ∀ᶠ z in 𝓝 y, β z = 1 := by sorry
