-- Prove2me | Theorems.hex_c9.hex_cf.Thm_OAI_PlanarBoundary_encoded_budget_hasSum
-- name    : OAI.PlanarBoundary.encoded_budget_hasSum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T19:53:09.399188+00:00
-- url     : https://prove2.me/theorems/c9cf41c7-3aec-4ef6-a63f-b125342a22aa
-- title:
--   The total Peierls budget over all codes
-- statement:
--   With the contour error $\varepsilon_0=\frac12\cdot10^{-14}$, the series over code lengths converges with sum
--   $$
--   \sum_{n\ge0}4n\cdot4^n\,(2\varepsilon_0)^{n/7}=\frac{25}{144}.
--   $$
--
--   Here $4n\cdot4^n$ counts codes of length $n$ and $(2\varepsilon_0)^{n/7}$ bounds each blocking probability.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/CriticalZ3/Peierls.lean#L96-L109

import Mathlib
import Definitions.hex_0b.hex_00.Def_CriticalZ3
import Definitions.hex_9b.hex_ae.Def_OAI_Probability_CriticalZ3_Basic
import Definitions.hex_59.hex_02.Def_OAI_Probability_CriticalZ3_ProductCylinder
import Definitions.hex_c7.hex_38.Def_OAI_Probability_CriticalZ3_Symmetry
import Definitions.hex_82.hex_3b.Def_OAI_Probability_CriticalZ3_QuarterFaces
import Definitions.hex_29.hex_59.Def_OAI_Probability_CriticalZ3_Resampling
import Definitions.hex_b6.hex_ae.Def_OAI_Probability_CriticalZ3_HyperedgeComparison
import Definitions.hex_1a.hex_ef.Def_OAI_Probability_CriticalZ3_LatticeGraph
import Definitions.hex_55.hex_67.Def_OAI_Probability_CriticalZ3_BoxGeometry
import Definitions.hex_02.hex_29.Def_OAI_Probability_CriticalZ3_LatticePaths
import Definitions.hex_fc.hex_d7.Def_OAI_Probability_CriticalZ3_EntryLayers
import Definitions.hex_98.hex_2d.Def_OAI_Probability_CriticalZ3_SeedTrials
import Definitions.hex_8e.hex_08.Def_OAI_Probability_CriticalZ3_Conditioning
import Definitions.hex_1b.hex_00.Def_OAI_Probability_CriticalZ3_ConditionalQuality
import Definitions.hex_b3.hex_6b.Def_OAI_Probability_CriticalZ3_TrialCounts
import Definitions.hex_c4.hex_76.Def_OAI_Probability_CriticalZ3_ShellProbability
import Definitions.hex_8d.hex_7d.Def_OAI_Probability_CriticalZ3_SeedQuality
import Definitions.hex_d7.hex_6d.Def_OAI_Probability_CriticalZ3_Scales
import Definitions.hex_a1.hex_ae.Def_OAI_Probability_CriticalZ3_Relay
import Definitions.hex_5c.hex_78.Def_OAI_Probability_CriticalZ3_RelayProbability
import Definitions.hex_69.hex_b1.Def_OAI_Probability_CriticalZ3_FiniteTrails
import Definitions.hex_ba.hex_d1.Def_OAI_Probability_CriticalZ3_PlanarBoundary
import Definitions.hex_1e.hex_d7.Def_OAI_Probability_CriticalZ3_Matching
import Definitions.hex_68.hex_6c.Def_OAI_Probability_CriticalZ3_Peierls

open OAI OAI.PlanarBoundary
universe uOmega
open _root_.MeasureTheory ProbabilityTheory Classical Filter Topology Function
open scoped ENNReal BigOperators Matrix
open Filter Topology
open Classical _root_.MeasureTheory ProbabilityTheory
variable {Ω : Type uOmega} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem OAI.PlanarBoundary.encoded_budget_hasSum :
    HasSum (fun n : ℕ => 4*(n : ℝ)*4^n*(2*CriticalScales.contourError)^((n : ℝ)/7)) (25/144 : ℝ) := by sorry
