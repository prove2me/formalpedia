-- Prove2me | Theorems.hex_84.hex_72.Thm_OAI_BlockPercolation_survival
-- name    : OAI.BlockPercolation.survival
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T20:09:45.431987+00:00
-- url     : https://prove2.me/theorems/847245ae-77f8-418b-8600-13433077c077
-- title:
--   Planar block percolation survives near parameter one
-- statement:
--   Let each planar cell $v\in\mathbb Z^2$ carry a block $J(v)$ of at most two bits, with pairwise disjoint blocks, and let all bits be open independently with probability $p$, where $2(1-p)\le\varepsilon_0$. If an event $A$ contains every configuration in which the active cluster of $(0,0)$ is infinite (a cell is active if all its bits are open), then
--   $$
--   \mathbb P_p(A)>0 .
--   $$
--
--   It shows that the critical parameter is strictly less than one.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/CriticalZ3/Subunit.lean#L86-L120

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
import Definitions.hex_8b.hex_11.Def_OAI_Probability_CriticalZ3_Coarse
import Definitions.hex_2d.hex_5b.Def_OAI_Probability_CriticalZ3_AdaptiveReveals
import Definitions.hex_51.hex_dc.Def_OAI_Probability_CriticalZ3_Exploration
import Definitions.hex_f2.hex_72.Def_OAI_Probability_CriticalZ3_ExplorationInvariant
import Definitions.hex_fa.hex_03.Def_OAI_Probability_CriticalZ3_ExplorationConnectivity
import Definitions.hex_a3.hex_f4.Def_OAI_Probability_CriticalZ3_ExplorationSurvival
import Definitions.hex_f0.hex_cd.Def_OAI_Probability_CriticalZ3_Subunit

open OAI OAI.BlockPercolation
open _root_.MeasureTheory ProbabilityTheory Classical Filter Topology Function
open scoped ENNReal BigOperators Matrix
open Classical _root_.MeasureTheory ProbabilityTheory PlanarBoundary
variable {E : Type}

theorem OAI.BlockPercolation.survival (p : Set.Icc (0 : ℝ) 1) (J : Point → Finset E)
    (hJ : Pairwise (fun u v => Disjoint (J u) (J v))) (hcard : ∀ v, (J v).card ≤ 2)
    (hp : 2*(1-(p : ℝ)) ≤ CriticalScales.contourError)
    (A : Set (E → Bool))
    (hA : ∀ ω, (cluster J ω).Infinite → ω ∈ A) :
    0 < ProductCylinder.law (fun _ : E => p) A := by sorry
