-- Prove2me | Theorems.hex_70.hex_71.Thm_NetworkEquilibriumCLS_LinearNash_norflip_to_maxcut
-- name    : NetworkEquilibriumCLS.LinearNash.norflip_to_maxcut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:43:16.618968+00:00
-- url     : https://prove2.me/theorems/7071bc9e-c0a5-45d4-8b54-031657f15afa
-- title:
--   Normal-form Circuit-Flip reduces to Local Max-Cut (Tscheuschner, Theorem 4.4.2)
-- statement:
--   **Circuit-Flip on normal-form NOR circuits reduces to Local Max-Cut** under polynomial-time search reductions. This is the reduction in the proof of the Completeness Theorem (Theorem 4.4.2, pp.98–118 of the dissertation), applied to unbounded-degree graphs.
--
--   The source problem `norFlipSearch` is defined as follows. An instance is a NOR circuit $D$ in the normal form of p.98: it computes value bits $G_1..G_m$ and their negations $G_{m+1..2m}$, two copies of a better-neighbour vector, and input copies $G_{N-n+k}=\neg X_k$. An answer is an input $s\in\{0,1\}^n$ such that $D(s')\le D(s)$ for every one-bit flip $s'$ of $s$.
--
--   The target problem `maxcutSearch` takes a symmetric nonnegative integer weight matrix $w$ on $n'$ vertices. Its answers are local maxima of the cut $\sum_{i<j,\;b_i\ne b_j}w_{ij}$ under single-vertex flips.
--
--   Formally, there are polynomial-time maps $f$ and $g$ such that for every code $x$ of a valid instance $D$, $f(x)$ is the code of a weight matrix $w$. Moreover, for every local max-cut $b$ of $w$, $g(x,b)$ is an answer of $D$.
--
--   The graph is $G_C$ of the dissertation, built from components of Types 1–15. Components of Types 1–7 are the weighted gadgets of Figures 4.4–4.10: the gate subgraphs $S^\kappa_i$, the check chains $y^\kappa,z^\kappa$, the comparison nodes $d^0,d^1$, and the better-neighbour transfer through $\theta,\eta,\lambda$. Components of Types 8–15 are the "looks at / biases" subgraphs $G_f$ of the Constituting Theorem 3.3.1(ii).
--
--   Since the degree bound is not required here, the comparing nodes are not degraded (Section 4.3 is skipped). A local optimum then gives every comparing node the color that the Substituting Lemma 4.3.3 gives it in the degraded graph. The decoder reads the colors of the input nodes $x^0$, relative to the color of the constant $0$.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), Theorem 4.4.2 (Completeness Theorem) and its proof, printed pp.98–118 (PDF pp.108–128), Figures 4.4–4.10, Tables 4.1–4.3, Lemmas 4.4.3–4.4.25; Theorem 3.3.1(ii) (Constituting Theorem), pp.22–24

import Definitions.hex_37.hex_ee.Def_NetworkEquilibriumCLS_LinearNash_NorFlip
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

theorem NetworkEquilibriumCLS.LinearNash.norflip_to_maxcut : NetworkEquilibriumCLS.LinearNash.SearchReduces NetworkEquilibriumCLS.LinearNash.norFlipSearch NetworkEquilibriumCLS.LinearNash.maxcutSearch := by sorry
