-- Prove2me | Theorems.hex_9a.hex_77.Thm_OAI_CriticalZ3_Coarse_initial_valid
-- name    : OAI.CriticalZ3.Coarse.initial_valid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T20:07:57.632799+00:00
-- url     : https://prove2.me/theorems/9a7777e5-9572-451a-9e6a-e051f82f1715
-- title:
--   The initial exploration state is valid
-- statement:
--   The coarse exploration at scale $r$ processes planar cells $v$ in queue order: it reveals the unknown bits of the block of $v$ (the cube $Q_r(v)$ of radius $10r$ around $((20r+1)v_1,(20r+1)v_2,0)$, with the interface to its parent), accepts $v$ as good if its packet event holds and all unvisited neighbours are likely given the revealed bits, and otherwise marks it bad. For scale data $s_c$, the initial state at scale $r$ is valid for $q,\delta$. In this state the root bits are known and open, cell $0$ is processed, and the queue holds the four children of the root packet:
--   $$
--   \mathbb P_q(\text{child event}\mid\text{root bits open})>1-\delta\quad\text{for each child}.
--   $$
--
--   This starts the exploration from the root block.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/CriticalZ3/ExplorationConnectivity.lean#L164-L188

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

open OAI OAI.CriticalZ3 OAI.CriticalZ3.Coarse
open _root_.MeasureTheory ProbabilityTheory Classical Filter Topology Function
open scoped ENNReal BigOperators Matrix
open _root_.MeasureTheory ProbabilityTheory Classical InfiniteConditioning

theorem OAI.CriticalZ3.Coarse.initial_valid {m : Model} (sc : ScaleData m) : (initial m sc.r).Valid sc.q sc.δ := by sorry
