-- Prove2me | Theorems.hex_ad.hex_df.Thm_OAI_ParityWL_separate_indicator_mem
-- name    : OAI.ParityWL.separate_indicator_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T05:06:18.375371+00:00
-- url     : https://prove2.me/theorems/addf4c14-cc55-40e7-a18e-ee366bf4d933
-- title:
--   Separate Weisfeiler–Leman color classes lie in the span of rooted test counts of bag size $t\ge k$
-- statement:
--   Let $G$ and $H$ be finite simple graphs with vertex sets $V$ and $W$, and let $k,t\in\mathbb N$ satisfy $k\le t$. All functions below are defined on the disjoint union $\mathcal X_k=V^k\sqcup W^k$ of the $k$-tuples of $G$ and the $k$-tuples of $H$; for $x\in\mathcal X_k$ write $\Gamma_x\in\{G,H\}$ for the graph that $x$ comes from and $U_x$ for its vertex set.
--
--   **Rooted tests.** A rooted test $F$ with $k$ roots and bag size $t$ consists of a finite set $A$ with a symmetric relation $R$ (loops allowed), roots $\rho_1,\dots,\rho_k\in A$ (not necessarily distinct), and a rooted tree decomposition of $(A,R)$ in which every pair related by $R$ lies in a common bag, the nodes whose bags contain a fixed element of $A$ form a subtree, every bag has at most $t$ elements, every non-root bag shares fewer than $t$ elements with the bag of its parent, and the root bag is exactly $\{\rho_1,\dots,\rho_k\}$. Its count at $x\in\mathcal X_k$ is
--   $$
--   \hom_F(x)=\#\bigl\{f:A\to U_x \;:\; f(a)f(b)\in E(\Gamma_x)\text{ whenever } aRb,\ \text{and } f(\rho_i)=x_i \text{ for } i=1,\dots,k\bigr\}.
--   $$
--   The test space $\mathcal S_{k,t}(G,H)\subseteq\mathbb Q^{\mathcal X_k}$ is the $\mathbb Q$-linear span of all functions $x\mapsto\hom_F(x)$, where $F$ ranges over rooted tests with $k$ roots and bag size $t$.
--
--   **Separate colors.** Let $\mathcal C_0$ be the set of $k\times k$ arrays with entries in $\{0,1\}^2$, and $\mathcal C_{r+1}=\mathcal C_r\times\mathcal M(\mathcal C_r)^{k}$, where $\mathcal M(S)$ denotes the finite multisets over $S$. The round-$0$ color $c^0(x)\in\mathcal C_0$ is the atomic type of $x$: its $(i,j)$ entry records whether $x_i=x_j$ and whether $x_ix_j\in E(\Gamma_x)$. Inductively,
--   $$
--   c^{r+1}(x)=\Bigl(c^{r}(x),\ \bigl(M_1(x),\dots,M_k(x)\bigr)\Bigr),\qquad M_i(x)=\bigl\{\!\!\bigl\{c^{r}(x[i\mapsto v]) : v\in U_x\bigr\}\!\!\bigr\},
--   $$
--   where $x[i\mapsto v]$ is $x$ with its $i$-th entry replaced by $v$; thus each coordinate keeps its own multiset. Tuples of $G$ and of $H$ are colored in the same sets $\mathcal C_r$, so their colors can be compared.
--
--   **Statement.** For every round $r\ge 0$ and every $d\in\mathcal C_r$, the indicator of the color class of $d$ lies in the test space:
--   $$
--   \mathbf 1[c^{r}=d]\in\mathcal S_{k,t}(G,H),\qquad\text{where}\quad \mathbf 1[c^{r}=d](x)=\begin{cases}1,& c^{r}(x)=d,\\ 0,&\text{otherwise.}\end{cases}
--   $$
--
--   Consequently, two finite families of tuples that receive the same total count from every rooted test with $k$ roots and bag size $t$ have the same multiset of separate colors at every round. The coloring $c^r$ is the separate (often called oblivious) form of $k$-dimensional Weisfeiler–Leman refinement; it needs one bag element less than the joint form, and the case $t=k$ is what turns equality of homomorphism counts from tree-decomposed patterns into separate $k$-WL equivalence of the zero and star parity lifts, both for the two lifts themselves and for the pure comparison inside their disjoint union.
--
--   **Formalization Note** The tuple set is `TuplePair V W k`, i.e. `(Fin k → V) ⊕ (Fin k → W)`; the coloring is `pairSeparate G H k r`, which applies `separateColor` on each summand; the span is the rational submodule `testSpan G H k t`, and tests are the structure `RootedTest k t`, whose tree is a `RankedBagTree` (the subtree condition is expressed through a highest node `top` containing each element together with convexity along ancestor chains). The color `d` ranges over the whole type `SeparateColor k r`, so colors realized by no tuple are allowed; their indicator is the zero function.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/ParityLifts/ColorSpan.lean#L142-L174

import Mathlib
import Definitions.hex_33.hex_85.Def_ParityLifts
import Definitions.hex_da.hex_fb.Def_OAI_Combinatorics_ParityLifts_LiftCounts
import Definitions.hex_b0.hex_00.Def_OAI_Combinatorics_ParityLifts_WeightedDual
import Definitions.hex_0f.hex_91.Def_OAI_Combinatorics_ParityLifts_Masses
import Definitions.hex_5e.hex_b6.Def_OAI_Combinatorics_ParityLifts_BaseLabels
import Definitions.hex_53.hex_11.Def_OAI_Combinatorics_ParityLifts_BalancedBags
import Definitions.hex_2c.hex_9a.Def_OAI_Combinatorics_ParityLifts_DecompositionCuts
import Definitions.hex_6b.hex_e7.Def_OAI_Combinatorics_ParityLifts_Witnesses
import Definitions.hex_2d.hex_29.Def_OAI_Combinatorics_ParityLifts_BagTrees
import Definitions.hex_4d.hex_89.Def_OAI_Combinatorics_ParityLifts_TagSizes
import Definitions.hex_65.hex_83.Def_OAI_Combinatorics_ParityLifts_Detection
import Definitions.hex_55.hex_90.Def_OAI_Combinatorics_ParityLifts_RankedTrees
import Definitions.hex_4b.hex_3a.Def_OAI_Combinatorics_ParityLifts_RootedTests
import Definitions.hex_18.hex_78.Def_OAI_Combinatorics_ParityLifts_GlueTrees
import Definitions.hex_76.hex_c6.Def_OAI_Combinatorics_ParityLifts_GlueVertices
import Definitions.hex_99.hex_07.Def_OAI_Combinatorics_ParityLifts_Rerooting
import Definitions.hex_7b.hex_96.Def_OAI_Combinatorics_ParityLifts_TestAlgebra
import Definitions.hex_22.hex_40.Def_OAI_Combinatorics_ParityLifts_Interpolation
import Definitions.hex_a2.hex_ae.Def_OAI_Combinatorics_ParityLifts_ColorSpan

open OAI OAI.ParityWL
open scoped BigOperators
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W)

theorem OAI.ParityWL.separate_indicator_mem {k t : ℕ} (hkt : k ≤ t) (r : ℕ) (d : SeparateColor k r) :
    (fun x => if pairSeparate G H k r x = d then (1 : ℚ) else 0) ∈ testSpan G H k t := by sorry
