-- Prove2me | Theorems.hex_d7.hex_5a.Thm_OAI_DiscreteFree_hasBAP_of_contractive_retract
-- name    : OAI.DiscreteFree.hasBAP_of_contractive_retract
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T10:19:09.001054+00:00
-- url     : https://prove2.me/theorems/d75ac89e-6bbd-41aa-9e33-9022d620d220
-- title:
--   The bounded approximation property with constant $\Lambda$ passes to contractive retracts
-- statement:
--   Let $X$ be a real normed space and $\Lambda\in\mathbb R$. Say that $X$ has the *$\Lambda$-bounded approximation property* ($\Lambda$-BAP) if the following holds. For every compact set $C\subseteq X$ and every $\varepsilon>0$, there are a bounded linear operator $T\colon X\to X$ of finite rank (its range is finite-dimensional) with $\|T\|\le\Lambda$, and a number $\eta<\varepsilon$, such that $\|Tu-u\|\le\eta$ for all $u\in C$.
--
--   **Theorem.** Let $E$ and $F$ be real normed spaces, and let $I\colon E\to F$ and $P\colon F\to E$ be bounded linear operators with
--
--   $$
--   \|I\|\le1,\qquad \|P\|\le1,\qquad P\circ I=\mathrm{id}_E .
--   $$
--
--   If $F$ has the $\Lambda$-BAP for some $\Lambda\in\mathbb R$, then $E$ has the $\Lambda$-BAP with the same constant $\Lambda$.
--
--   Under these hypotheses, $I$ is automatically an isometric embedding and $IP$ is a norm-one projection of $F$ onto $I(E)$. The theorem therefore says that the BAP constant does not increase when passing to a $1$-complemented subspace. In the main construction it transfers a bounded approximation property from the free space of a wedge of metric spaces to the free space of each component. As a result, a component that fails the $\Lambda$-BAP rules out the $\Lambda$-BAP for the whole wedge.
--
--   **Formalization Note** `HasBAP X Λ` is the compact-uniform formulation above, phrased with an explicit $\eta<\varepsilon$. Completeness of $E$ and $F$ is not assumed, and $\Lambda$ is an arbitrary real number.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/WedgeApproximation.lean#L37-L56

import Mathlib
import Definitions.hex_3f.hex_71.Def_DiscreteLipschitzFree
import Definitions.hex_22.hex_69.Def_OAI_Analysis_LipschitzFree_PortGraphs
import Definitions.hex_fd.hex_95.Def_OAI_Analysis_LipschitzFree_RenormingModel
import Definitions.hex_c9.hex_7a.Def_OAI_Analysis_LipschitzFree_Model
import Definitions.hex_d0.hex_c3.Def_OAI_Analysis_LipschitzFree_Parameters
import Definitions.hex_98.hex_70.Def_OAI_Analysis_LipschitzFree_BoxLabels
import Definitions.hex_ce.hex_58.Def_OAI_Analysis_LipschitzFree_MetricClosure
import Definitions.hex_33.hex_36.Def_OAI_Analysis_LipschitzFree_MetricBlock
import Definitions.hex_4f.hex_27.Def_OAI_Analysis_LipschitzFree_Attachment
import Definitions.hex_18.hex_5b.Def_OAI_Analysis_LipschitzFree_Words
import Definitions.hex_5f.hex_ce.Def_OAI_Analysis_LipschitzFree_StatePaths
import Definitions.hex_16.hex_d9.Def_OAI_Analysis_LipschitzFree_SignedTests
import Definitions.hex_02.hex_95.Def_OAI_Analysis_LipschitzFree_GraphWalks
import Definitions.hex_0d.hex_6a.Def_OAI_Analysis_LipschitzFree_Evaluation
import Definitions.hex_d4.hex_76.Def_OAI_Analysis_LipschitzFree_Coordinates
import Definitions.hex_78.hex_ae.Def_OAI_Analysis_LipschitzFree_AffineWeights
import Definitions.hex_2b.hex_ac.Def_OAI_Analysis_LipschitzFree_LabelBumps
import Definitions.hex_45.hex_29.Def_OAI_Analysis_LipschitzFree_ScalarTests
import Definitions.hex_fa.hex_71.Def_OAI_Analysis_LipschitzFree_FiniteQuotients
import Definitions.hex_8c.hex_e6.Def_OAI_Analysis_LipschitzFree_GraphGirth
import Definitions.hex_22.hex_e6.Def_OAI_Analysis_LipschitzFree_ColorCounting
import Definitions.hex_5c.hex_78.Def_OAI_Analysis_LipschitzFree_GraphColoring
import Definitions.hex_8c.hex_0c.Def_OAI_Analysis_LipschitzFree_BlockObstruction
import Definitions.hex_60.hex_9c.Def_OAI_Analysis_LipschitzFree_Functor
import Definitions.hex_0a.hex_63.Def_OAI_Analysis_LipschitzFree_Wedge
import Definitions.hex_17.hex_eb.Def_OAI_Analysis_LipschitzFree_RetainedWedge
import Definitions.hex_80.hex_bb.Def_OAI_Analysis_LipschitzFree_WedgeApproximation

open OAI OAI.DiscreteFree
open scoped BigOperators ENNReal
open scoped Classical BigOperators
variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem OAI.DiscreteFree.hasBAP_of_contractive_retract (I : E →L[ℝ] F) (P : F →L[ℝ] E)
    (hI : ‖I‖ ≤ 1) (hP : ‖P‖ ≤ 1) (hPI : P.comp I = ContinuousLinearMap.id ℝ E)
    (Λ : ℝ) (h : HasBAP F Λ) : HasBAP E Λ := by sorry
