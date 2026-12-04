-- Prove2me | Theorems.hex_d5.hex_d4.Thm_GlobalTheory_AmbMetric_exists_local_ext
-- name    : GlobalTheory.AmbMetric.exists_local_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:22:36.798178+00:00
-- url     : https://prove2.me/theorems/d5d4626f-62f9-51ac-8ff8-ab804ae0f476
-- title:
--   Amb Metric: exists local ext
-- statement:
--   The Amb Metric construction uses the exists local ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricLoc.lean#L17-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricLoc.lean#L17-L66

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_18.hex_88.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricLoc
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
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
open GlobalTheory GlobalTheory.AmbMetric
variable {k : Type} [CommRing k]

theorem GlobalTheory.AmbMetric.exists_local_ext {P X : Scheme.{0}} {q : P ⟶ Sp k} {p : X ⟶ Sp k} (i : X ⟶ P) [IsClosedImmersion i]
    (hi : i ≫ q = p) {σ : k →+* ℂ} (f : CxPts p σ → ℝ) (x₀ : CxPts p σ) (hf : CInfAt f x₀) :
    ∃ (V : Set (CxPts q σ)) (θ : CxPts q σ → ℝ), IsOpen V ∧ PtsOver.map i hi (spMap σ) x₀ ∈ V ∧
      (∀ y ∈ V, CInfAt θ y) ∧ ∀ x, PtsOver.map i hi (spMap σ) x ∈ V → θ (PtsOver.map i hi (spMap σ) x) = f x := by sorry
