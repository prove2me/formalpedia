-- Prove2me | Theorems.hex_65.hex_f0.Thm_OAI_Release075_MarkedLineData_presentation_wordHyperbolic
-- name    : OAI.Release075.MarkedLineData.presentation_wordHyperbolic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T08:37:34.828985+00:00
-- url     : https://prove2.me/theorems/65f0b86b-8d27-499b-be0e-bdcef10b7634
-- title:
--   The marked-line presentation is word hyperbolic
-- statement:
--   Let $d$ be marked-line data over a prime $q$ with parameter $r>0$ and let $\Gamma$ be the presented group of its block presentation. Then $\Gamma$ is word hyperbolic in the thin-triangle sense. The finite generating set $S$ of generator images has connected Cayley graph, and with
--   $$
--   \delta=10000\cdot115,
--   $$
--   every vertex of a side of a geodesic triangle in the Cayley graph is within distance $\delta$ of one of the other two sides.
--
--   This is the hyperbolicity part of the main theorem.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/GroupTheory/Hyperbolic/Hyperbolicity.lean#L17-L49

import Mathlib
import Definitions.hex_18.hex_ee.Def_TorsionFreeHyperbolic
import Definitions.hex_d0.hex_e3.Def_OAI_GroupTheory_Hyperbolic_MatrixRank
import Definitions.hex_cb.hex_ba.Def_OAI_GroupTheory_Hyperbolic_Incidence
import Definitions.hex_5a.hex_e3.Def_OAI_GroupTheory_Hyperbolic_Presentation
import Definitions.hex_50.hex_cc.Def_OAI_GroupTheory_Hyperbolic_WordPaths
import Definitions.hex_ba.hex_8d.Def_OAI_GroupTheory_Hyperbolic_PermutationCycles
import Definitions.hex_88.hex_ee.Def_OAI_GroupTheory_Hyperbolic_Planarity
import Definitions.hex_ba.hex_45.Def_OAI_GroupTheory_Hyperbolic_RePairing
import Definitions.hex_a2.hex_4b.Def_OAI_GroupTheory_Hyperbolic_TriangleFilling
import Definitions.hex_ff.hex_17.Def_OAI_GroupTheory_Hyperbolic_Words
import Definitions.hex_8b.hex_10.Def_OAI_GroupTheory_Hyperbolic_Dipoles
import Definitions.hex_78.hex_fa.Def_OAI_GroupTheory_Hyperbolic_Ribbons
import Definitions.hex_83.hex_f0.Def_OAI_GroupTheory_Hyperbolic_Links
import Definitions.hex_53.hex_c2.Def_OAI_GroupTheory_Hyperbolic_LiftedFilling
import Definitions.hex_af.hex_93.Def_OAI_GroupTheory_Hyperbolic_Spheres
import Definitions.hex_2d.hex_ed.Def_OAI_GroupTheory_Hyperbolic_FullFilling
import Definitions.hex_98.hex_68.Def_OAI_GroupTheory_Hyperbolic_FullGluing
import Definitions.hex_d9.hex_ec.Def_OAI_GroupTheory_Hyperbolic_Chains
import Definitions.hex_b9.hex_80.Def_OAI_GroupTheory_Hyperbolic_CyclicAction
import Definitions.hex_05.hex_4f.Def_OAI_GroupTheory_Hyperbolic_FullChains
import Definitions.hex_b1.hex_9b.Def_OAI_GroupTheory_Hyperbolic_BasedWords
import Definitions.hex_57.hex_7d.Def_OAI_GroupTheory_Hyperbolic_DiscreteMetric
import Definitions.hex_32.hex_96.Def_OAI_GroupTheory_Hyperbolic_ThinTriangles
import Definitions.hex_f1.hex_cb.Def_OAI_GroupTheory_Hyperbolic_CayleyMetric
import Definitions.hex_dc.hex_ce.Def_OAI_GroupTheory_Hyperbolic_CayleyPaths

open OAI OAI.Release075 OAI.Release075.MarkedLineData
variable {q r : ℕ} [Fact q.Prime] (d : MarkedLineData q r) (hr : 0 < r)

theorem OAI.Release075.MarkedLineData.presentation_wordHyperbolic : WordHyperbolic (d.presentation hr).GroupType := by sorry
