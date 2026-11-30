-- Prove2me | Theorems.hex_d7.hex_17.Thm_OAI_LatticeRelay_translation_face
-- name    : OAI.LatticeRelay.translation_face
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T19:37:28.683479+00:00
-- url     : https://prove2.me/theorems/d71749ce-a6f5-4573-af47-e089f7d11d83
-- title:
--   Translation steps move quarter-faces forward along the axis
-- statement:
--   In $\mathbb Z^3$, $\mathrm{Rect}(c,w)=\{x:|x_i-c_i|\le w_i\}$, and a quarter-face of the cube of size $s$ around $u$ lies in a face plane $x_h=u_h\pm s$ with the other coordinates in half-ranges of length $s$; inward signs point towards $0$. If $s\le w$ and $u$ lies in the cube of radius $w$ around $(a,0,0)$, then the quarter-face of size $s$ around $u$ with normal $e_0$, pointing forward in coordinate $0$ and inward in the others, lies in the cube of radius $w$ around $(a+s,0,0)$:
--   $$
--   \mathrm{QF}(u,s,0,\mathrm{fwd}(u))\subseteq\mathrm{Cube}\bigl((a+s,0,0),w\bigr).
--   $$
--
--   This handles the translation steps of the relay route.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/CriticalZ3/Relay.lean#L110-L125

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

open OAI OAI.LatticeRelay
open _root_.MeasureTheory ProbabilityTheory Classical Filter Topology
open scoped ENNReal BigOperators Matrix
open Set

theorem OAI.LatticeRelay.translation_face {a s w : ℤ} (hs : s ≤ w) {u : Vertex}
    (hu : u ∈ Cube (axisCenter a) w) :
    QuarterFace u s 0 (forwardInward u) ⊆ Cube (axisCenter (a+s)) w := by sorry
