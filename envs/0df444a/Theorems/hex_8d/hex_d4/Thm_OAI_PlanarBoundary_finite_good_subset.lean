-- Prove2me | Theorems.hex_8d.hex_d4.Thm_OAI_PlanarBoundary_finite_good_subset
-- name    : OAI.PlanarBoundary.finite_good_subset
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T19:54:11.777964+00:00
-- url     : https://prove2.me/theorems/8dd41c24-337c-4f2b-9c2f-cf8a8ed07b07
-- title:
--   A finite good region around the origin is enclosed by a blocked contour
-- statement:
--   A code of length $n$ is a starting column below $2n$, a starting row and a word of $n$ directions, tracing $n$ consecutive unit sides; it is valid if the traced sides are distinct boundary sides of some finite cell set. A code is blocked at $\omega$ if each traced side has a bad inner or outer cell. Suppose that whenever the set $\mathrm{Good}(\omega)$ of planar cells is finite, every cell outside it adjacent to a good cell is bad. Then the event that $\mathrm{Good}(\omega)$ is finite and contains $(0,0)$ is contained in the union over $n$ and valid codes $c$ of length $n$ of the events that $c$ is blocked:
--   $$
--   \{|\mathrm{Good}|<\infty,\ (0,0)\in\mathrm{Good}\}\subseteq\bigcup_n\bigcup_{c\ \text{valid}}\{c\ \text{blocked}\}.
--   $$
--
--   This is the Peierls contour argument for the coarse exploration.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/CriticalZ3/Peierls.lean#L111-L129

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

omit [MeasurableSpace Ω] in
theorem OAI.PlanarBoundary.finite_good_subset (Good : Ω → Set Point) (Bad : Point → Set Ω)
    (houtside : ∀ ω, (Good ω).Finite → ∀ x ∈ Good ω, ∀ d : Direction,
      x+outward d ∉ Good ω → ω ∈ Bad (x+outward d)) :
    {ω | (Good ω).Finite ∧ (0,0) ∈ Good ω} ⊆
      ⋃ n, ⋃ c : {c : Code n // Valid c}, candidate Bad c := by sorry
