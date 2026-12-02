-- Prove2me | Theorems.hex_c6.hex_5a.Thm_GlobalTheory_OTY_peak_isSecOn
-- name    : GlobalTheory.OTY.peak_isSecOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:03:36.41815+00:00
-- url     : https://prove2.me/theorems/c65a4412-187c-5002-8860-3068ed223f92
-- title:
--   OTY: peak is Sec On
-- statement:
--   The OTY construction uses the peak is Sec On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeakSectionSmallDbarEnergy.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeakSectionSmallDbarEnergy.lean#L17-L29

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b0.hex_0b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxB
import Definitions.hex_67.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeI
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_1c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSectionCutoffMulHolomorphicStatement
import Definitions.hex_98.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEnergyCutoffMulSectionLeStatement
import Definitions.hex_0e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBumpChartBallHalfOneStatement
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeakSectionSmallDbarEnergy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.OTY

theorem GlobalTheory.OTY.peak_isSecOn {n : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ι La : Type} [AddCommGroup La]
    (A : WeightedAtlas n Y ι La) (la : La) (i : ι) (W : Set Y) (hW : W ⊆ (A.chart i).source)
    (u : V n → ℂ) (hu : Differentiable ℂ u) :
    A.IsSecOn la W (fun j y => A.g la j i y * u (A.chart i y)) := by sorry
