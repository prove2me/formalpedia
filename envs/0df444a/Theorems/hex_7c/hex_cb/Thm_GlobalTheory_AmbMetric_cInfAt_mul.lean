-- Prove2me | Theorems.hex_7c.hex_cb.Thm_GlobalTheory_AmbMetric_cInfAt_mul
-- name    : GlobalTheory.AmbMetric.cInfAt_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:17:00.535466+00:00
-- url     : https://prove2.me/theorems/7ccb4012-134c-5b05-bf67-bddd1d162a51
-- title:
--   Amb Metric: c Inf At mul
-- statement:
--   The Amb Metric construction uses the c Inf At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricPart.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricPart.lean#L22-L23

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
variable {P : Scheme.{0}} {q : P ⟶ Sp k} {σ : k →+* ℂ} {y : CxPts q σ}

theorem GlobalTheory.AmbMetric.cInfAt_mul {f g : CxPts q σ → ℝ} (hf : CInfAt f y) (hg : CInfAt g y) : CInfAt (fun z => f z * g z) y := by sorry
