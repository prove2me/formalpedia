-- Prove2me | Theorems.hex_71.hex_89.Thm_TCS500_Atlas_TCS7376
-- name    : TCS500.Atlas.TCS7376
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:37.764416+00:00
-- url     : https://prove2.me/theorems/71890465-9439-5aab-a34c-34f1e1917618
-- title:
--   Polylogarithmic-space streaming Euclidean MST estimation (TCS-7376)
-- statement:
--   Does there exist a uniform randomized one-pass insertion-only streaming algorithm A and absolute constants $C\ge1$, $K\ge1$ and integer $k\ge1$ such that, for every $n\ge2$, $d\ge1$, $\Delta\ge2$, and every stream of n distinct points in $\{0,\ldots,\Delta\}^{d}$, A uses at most
--
--
--   $$
--   K\bigl(d\lceil\log_2(n+2)\rceil\lceil\log_2(\Delta+2)\rceil\bigr)^k
--   $$
--
--
--   bits of working memory and returns a rational estimate Z satisfying
--
--
--   $$
--   \Pr[\operatorname{MST}(X)\le Z\le C\operatorname{MST}(X)]\ge 2/3?
--   $$
--
--
--   The stream order is arbitrary and fixed independently of the algorithm’s private random bits. The output estimates total Euclidean MST cost; it need not describe a tree. For polynomially bounded integer coordinates, the required space is $\mathrm{poly}(d\log n)$, as in the community proposal.
--
--   The point set X consists of the n distinct inserted vectors. Coordinates are nonnegative integers given in binary, and the parameters n,d and the bound $\Delta$ are supplied before the stream. The graph is complete on X; an edge between x and y has weight $\|x-y\|_2=(\sum_{j=1}^{d}(x_j-y_j)^2)^{1/2}$. The quantity $\operatorname{MST}(X)$ is the minimum sum of edge weights over all spanning trees of this graph. It is a real number even though the input coordinates are integers.
--
--   The algorithm is one fixed finite probabilistic Turing-machine program with a read-once input stream, private independent fair random bits, working tapes, and an output tape used only for the final rational estimate. An input record may be buffered, with those bits charged to memory. All retained state, counters, random seeds and postprocessing workspace count toward the space bound, on every input and every random tape. Consumed input cannot be revisited, and there are no deletions, extra passes, random-order promise, external storage, nonuniform advice or real-number registers. The machine must halt on every random tape; no separate update-time or total-time bound is imposed. The probability is over its coins for each fixed stream. The constants and exponent do not depend on n,d or the coordinate bound.
--
--   Dependence polynomial in the bit length of coordinates makes the finite-input convention explicit. In particular, for each fixed integer b and $\Delta\le n^b$, the bound has the proposal’s $\mathrm{poly}(d\log n)$ form. The logarithmic coordinate factor is recorded rather than silently treating arbitrary reals as constant-size words. The target allows d to grow, including $d=\Theta(\log n)$; a bound exponential in d does not qualify. The approximation constant can be any fixed finite C. Requiring the estimate to lie above the true cost is a normalization: a two-sided constant-factor estimate can be rescaled at the cost of changing C. Neither an explicit tree nor a $1+\varepsilon$ approximation is required.
--
--   Give a complete Lean-checked proof of existence of an algorithm satisfying the stated memory, pass and probability bounds for some absolute finite approximation constant, or prove the negation for every such algorithm and constants. An $n^{\varepsilon}$-space algorithm for a fixed positive $\varepsilon$, a factor growing with n, a multiple-pass algorithm, or a lower bound excluding only constants near 1 does not settle this target.
-- source:
--   TCS-7376, Polylogarithmic-space streaming Euclidean MST estimation, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7376. Xi Chen; Vincent Cohen-Addad; Rajesh Jayaram; Amit Levi; Erik Waingarten Streaming Euclidean MST to a Constant Factor, STOC 2023, pp. 156–169; author preprint arXiv:2212.06546v1, 13 December 2022, Section 1.1, Theorems 5 and 7; Section 7 lower bound. Grid representation is defined in Section 1. https://doi.org/10.1145/3564246.3585168. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Streams.lean (AtlasA.Stream.TCS7376).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS7376 :
    AtlasA.Stream.TCS7376 := by sorry
