-- Prove2me | Theorems.hex_c6.hex_be.Thm_OAI_CriticalZ3_exists_scales
-- name    : OAI.CriticalZ3.exists_scales
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T19:36:13.108983+00:00
-- url     : https://prove2.me/theorems/c6bed017-455b-406b-9d76-02caf5f41c2f
-- title:
--   Supercritical parameters admit scale data
-- statement:
--   For bond or site percolation on $\mathbb Z^3$, let $0<p<1$ and suppose the origin belongs to an infinite cluster with positive probability:
--   $$
--   \mathbb P_p\bigl(|\mathcal C(0)|=\infty\bigr)>0 .
--   $$
--   Then there are scale data with this $p$: tolerances, a seed size, numbers $K,R,r$, and $q\in(p/2,p)$ satisfying all budget inequalities and the quarter-face crossing bounds.
--
--   These scale data are the input to the coarse exploration.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/CriticalZ3/Scales.lean#L143-L183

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

open OAI OAI.CriticalZ3
open _root_.MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal BigOperators Matrix
open Filter Topology
open _root_.MeasureTheory ProbabilityTheory Classical

theorem OAI.CriticalZ3.exists_scales (model : Model) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hInf : 0 < model.law p (model.InfiniteAt 0)) : ∃ s : ScaleData model, s.p = p := by sorry
