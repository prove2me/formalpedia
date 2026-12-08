-- Prove2me | Theorems.hex_7f.hex_03.Thm_TCS500_Atlas_TCS2336
-- name    : TCS500.Atlas.TCS2336
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:06.149624+00:00
-- url     : https://prove2.me/theorems/7f03d329-d8fc-5c52-94db-084598aae168
-- title:
--   Square-root multiclass regret from Littlestone dimension (TCS-2336)
-- statement:
--   Does there exist a universal constant $C>0$ such that, for every pair of nonempty sets $X,Y$, every nonempty class $H\subseteq Y^X$ of Littlestone dimension at most $d$, and all integers $T\ge d\ge1$, the minimax expected regret satisfies
--
--   $$
--   R_T(H)\le C\sqrt{dT}?
--   $$
--
--    Infinite instance and label sets are allowed, and no regularity or computability restriction on the class is added. For the prediction game defined below,
--
--   $$
--   R_T(H)=\inf_A\ \sup_{(x_1,y_1),\ldots,(x_T,y_T)\in X\times Y}\left\{\sum_{t=1}^T(1-p_t(y_t))-\min_{h\in H}\sum_{t=1}^T\mathbf1\{h(x_t)\ne y_t\}\right\}.
--   $$
--
--    Here $p_t=A_t((x_1,y_1),\ldots,(x_{t-1},y_{t-1}),x_t)$ is a probability distribution on labels. The infimum ranges over all causal prediction rules, without computational restrictions.
--
--   A hypothesis $h\in H$ assigns a label from $Y$ to each instance in $X$. A depth-$r$ Littlestone tree is a complete binary tree with an instance at each internal node and two distinct labels from $Y$ on that node's outgoing edges; the pair of labels may vary by node. The tree is shattered if every root-to-leaf path has one fixed hypothesis agreeing with all its edge labels on its instance points. The dimension $\operatorname{Ldim}(H)$ is the largest shattered depth, or infinity if depths are unbounded. On each round the adversary presents $x_t$, the learner supplies $p_t$, and the adversary then reveals $y_t$. The learner observes the actual label before the next round and is charged expected zero-one loss $1-p_t(y_t)$. It does not observe future instances. The adversary may react to $p_t$; loss is the displayed expectation, not a reaction to a sampled label. The sequence need not be realizable by any hypothesis. The comparator is one fixed hypothesis chosen in hindsight, whose minimum loss exists since the possible losses are integers from zero to $T$. A distribution here is a function $p:Y\to[0,1]$ satisfying $\sum_{y\in Y}p(y)=1$, with this sum defined as the supremum of sums over finite subsets. It automatically has at most countable positive support. This atomic convention does not increase the best possible regret relative to arbitrary probability measures with measurable singletons: any missing atom mass can be assigned to one fixed label, increasing no zero-one loss. All histories and rules are arbitrary set functions, so no topology or measurability structure on $X,H$ is required. Rules may know $H$ and $T$, need not be proper, and have no runtime, memory, computability or finite-description bound. Infima and suprema need not be attained. Dimension zero means all hypotheses agree pointwise and zero regret is attainable. The range $T\ge d$ avoids the separate saturation regime because cumulative regret cannot exceed $T$. All requested comparison constants must be independent of the instance and label spaces, class, dimension and horizon.
--
--   Prove in Lean that $R_T(H)/\sqrt{dT}$ has a universal upper bound over the classes and horizons specified above, or prove that this ratio is unbounded on that domain.
-- source:
--   TCS-2336, Square-root multiclass regret from Littlestone dimension, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-2336. Steve Hanneke; Shay Moran; Vinod Raman; Unique Subedi; Ambuj Tewari Multiclass Online Learning and Uniform Convergence, COLT 2023, PMLR 195; §1.1 prediction-distribution regret; Definition 2; Theorem 1 and §3 upper bound; Open Problem 1; p. 9 footnote 4; §4.1 Theorems 8–9 with the stated regularity qualification https://proceedings.mlr.press/v195/hanneke23b.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Statistical.lean (Atlas500.B.tcs2336).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS2336 :
    Atlas500.B.tcs2336 := by sorry
