-- Prove2me | Theorems.hex_d5.hex_51.Thm_TCS500_Atlas_TCS6590
-- name    : TCS500.Atlas.TCS6590
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:24.388285+00:00
-- url     : https://prove2.me/theorems/d5510715-7afc-5e66-82f2-d431cce0ee26
-- title:
--   Factor-two subtour-LP gap for asymmetric TSP (TCS-6590)
-- statement:
--   Is $\operatorname{OPT}_{\mathrm{ATSP}}(c)\le2\,\mathrm{LP}_{\mathrm{ATSP}}(c)$ for every integer $n\ge2$ and every nonnegative directed metric $c$ on $n$ vertices with $\mathrm{LP}_{\mathrm{ATSP}}(c)>0$, using the Hamiltonian-tour objective and degree-constrained subtour linear program below? Equivalently, is the universal integrality gap $\Gamma_{\mathrm{ATSP}}=2$, since the matching lower bound is known? This is an existence inequality; no efficient rounding algorithm is required.
--
--   A directed metric is a function $c:V\times V\to\mathbb R_{\ge0}$ with $c(i,i)=0$ and $c(i,k)\le c(i,j)+c(j,k)$ for all i,j,k. Symmetry is not required, and distinct vertices may have zero distance. The complete directed graph has one arc $(i,j)$ for each $i\ne j$ and no loops. A Hamiltonian cycle visits every vertex once before returning to its start; its cost is the sum of its n arc costs. $\operatorname{OPT}_{\mathrm{ATSP}}(c)$ is the minimum over all such cycles. For $S\subseteq V, \delta ^{+}(S)=\{(i,j):i\in S,j\notin S\}$ and $\delta ^{-}(S)=\{(i,j):i\notin S,j\in S\}$; for a set of arcs F write $x(F)=\sum_{(i,j)\in F} x_{ij}$. $\mathrm{LP}_{\mathrm{ATSP}}(c)$ minimizes $\sum_{i\ne j} c(i,j)x_{ij}$ over real variables $x_{ij}\ge 0$ subject to $x(\delta ^{+}(\{v\}))=x(\delta ^{-}(\{v\}))=1$ for every v, and $x(\delta ^{+}(S))\ge 1$ for every nonempty proper $S\subsetneq V$. The degree equalities imply $x(\delta ^{+}(S))=x(\delta ^{-}(S))$, so an additional incoming-cut inequality would be redundant. No integrality restriction is placed on x. The feasible set is nonempty and compact; both optima are attained. Zero-LP instances are excluded from the ratio; they also have zero tour optimum. Indeed, the positive support of a zero-cost feasible solution is strongly connected by the cut constraints, and directed triangle inequalities then give zero distance between every ordered pair. For positive LP value, the integrality ratio is $\operatorname{OPT}_{\mathrm{ATSP}}(c)/\mathrm{LP}_{\mathrm{ATSP}}(c)$, and the overall gap is its supremum over all n and directed metrics. The question is a universal comparison of optimum values, without a running-time restriction on finding the tour. It concerns closed tours, not a prescribed-start/end path. The supremum is over every finite size and is not required to be attained. The usual factor-two conjecture asserts $\Gamma _{\mathrm{ATSP}}=2$, taking account of known approaching lower-bound families.
--
--   Prove in Lean that the integral-tour optimum is at most twice the positive subtour-LP optimum for every directed metric in the stated domain, or exhibit such a metric with ratio strictly greater than two.
-- source:
--   TCS-6590, Factor-two subtour-LP gap for asymmetric TSP, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6590. Vera Traub and Jens Vygen An Improved Approximation Algorithm for the Asymmetric Traveling Salesman Problem, SIAM Journal on Computing 51(1), pp. 139–173; published 22 February 2022. Full arXiv:1912.00670v2 introduction checked: integrality upper bound 22, subsequently improved in the authors’ book. https://epubs.siam.org/doi/10.1137/20M1339313. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Algorithms.lean (Atlas500.GroupC.TCS6590).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS6590 :
    Atlas500.GroupC.TCS6590 := by sorry
