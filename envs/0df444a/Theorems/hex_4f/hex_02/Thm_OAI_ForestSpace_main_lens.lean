-- Prove2me | Theorems.hex_4f.hex_02.Thm_OAI_ForestSpace_main_lens
-- name    : OAI.ForestSpace.main_lens
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T04:26:58.696785+00:00
-- url     : https://prove2.me/theorems/4f02ff83-c347-4bcd-bca9-d456c079f5a9
-- title:
--   Separated-midpoint (lens) inequality in the dual space $J(T)^*$
-- statement:
--   Let $T$ be the forest whose vertices are the pairs $(h,s)$ with $h\ge 1$ an integer and $s$ a finite sequence of natural numbers of length at most $h$, ordered by $(h,s)\le(h',s')$ if and only if $h=h'$ and $s$ is an initial segment of $s'$. Thus $T$ is the disjoint union, over $h\ge1$, of the countably branching rooted trees of height $h$. A *segment* of $T$ is a finite chain $S\subseteq T$ that is order-convex ($a,b\in S$ and $a\le c\le b$ imply $c\in S$). Let $J(T)$ be the completion of the space of finitely supported functions $u:T\to\mathbb{R}$ under the disjoint-segment norm
--
--   $$
--   \|u\|=\sup\Big\{\Big(\sum_{i=1}^m\Big(\sum_{v\in S_i}u(v)\Big)^2\Big)^{1/2}\ :\ S_1,\dots,S_m\subseteq T \text{ pairwise disjoint segments}\Big\},
--   $$
--
--   and let $J(T)^*$ be its full continuous dual, with the operator norm.
--
--   Let $R>0$ and $\varepsilon>0$. Let $x\in J(T)^*$ and let $(y_j)_{j\in\mathbb{N}}$ be a sequence in $J(T)^*$ such that $\|x+y_j\|\le R$ and $\|x-y_j\|\le R$ for every $j$, and $\|y_i-y_j\|\ge\varepsilon$ for all $i\ne j$. Then
--
--   $$
--   \frac{\varepsilon^2}{48}\ \le\ R^2-\|x\|^2 .
--   $$
--
--   Geometrically: if the lens $\{y:\|x+y\|\le R,\ \|x-y\|\le R\}$ contains an infinite $\varepsilon$-separated sequence, then $R^2-\|x\|^2\ge\varepsilon^2/48$. This is the lens property of $J(T)^*$. Through an edge-by-edge induction over iterated refinements of a single edge, it yields the lower bound $\sqrt{1+k/12}$ for the distortion of any bi-Lipschitz embedding of the countably branching diamond graph $D_k$ into $J(T)^*$.
--
--   **Formalization Note** $T$ is the type `Vertex` (a height `h ≥ 1` and a `Word` of length at most `h`, ordered by equal height and list prefix), `J Vertex` is the uniform completion of `TestVector Vertex` (finitely supported functions with the segment norm `rho`), and $J(T)^*$ is `FullDual Vertex = StrongDual ℝ (J Vertex)`. The conclusion is exactly the property `Diamond.LensProperty (FullDual Vertex)` specialized to the given data.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/ForestSpace/Lens.lean#L135-L152

import Mathlib
import Definitions.hex_9b.hex_77.Def_ForestSpace
import Definitions.hex_fc.hex_25.Def_OAI_Analysis_ForestSpace_Moduli
import Definitions.hex_08.hex_a1.Def_OAI_Analysis_ForestSpace_Segments
import Definitions.hex_d7.hex_35.Def_OAI_Analysis_ForestSpace_FiniteGeometry
import Definitions.hex_b5.hex_44.Def_OAI_Analysis_ForestSpace_Paired
import Definitions.hex_5e.hex_80.Def_OAI_Analysis_ForestSpace_Norm
import Definitions.hex_70.hex_48.Def_OAI_Analysis_ForestSpace_Completion
import Definitions.hex_85.hex_9c.Def_OAI_Analysis_ForestSpace_Polar
import Definitions.hex_62.hex_13.Def_OAI_Analysis_ForestSpace_Projections
import Definitions.hex_52.hex_12.Def_OAI_Analysis_ForestSpace_Renorming
import Definitions.hex_03.hex_80.Def_OAI_Analysis_ForestSpace_Coordinates
import Definitions.hex_6f.hex_55.Def_OAI_Analysis_ForestSpace_Trees
import Definitions.hex_53.hex_25.Def_OAI_Analysis_ForestSpace_Reflexivity
import Definitions.hex_83.hex_3b.Def_OAI_Analysis_ForestSpace_Components
import Definitions.hex_94.hex_70.Def_OAI_Analysis_ForestSpace_FullDual

open OAI OAI.ForestSpace
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem OAI.ForestSpace.main_lens (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (x : FullDual Vertex) (y : ℕ → FullDual Vertex)
    (hp : ∀ j, ‖x+y j‖ ≤ R) (hm : ∀ j, ‖x-y j‖ ≤ R)
    (hs : ∀ i j, i ≠ j → ε ≤ ‖y i-y j‖) :
    ε^2/48 ≤ R^2-‖x‖^2 := by sorry
