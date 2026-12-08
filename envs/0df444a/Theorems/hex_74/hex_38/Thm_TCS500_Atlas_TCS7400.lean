-- Prove2me | Theorems.hex_74.hex_38.Thm_TCS500_Atlas_TCS7400
-- name    : TCS500.Atlas.TCS7400
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:48.604382+00:00
-- url     : https://prove2.me/theorems/7438d200-b78f-5237-8151-1fc833f96086
-- title:
--   One-pass approximation scheme for random-order streaming matching (TCS-7400)
-- statement:
--   Is there one uniform randomized streaming algorithm, an integer $c\ge0$ and a total computable function $g:\{2,3,\ldots\}\to\mathbb N_{>0}$ with the following guarantee? For every $n\ge1$, every simple undirected graph $G$ on $[n]$, and every rational $0<\varepsilon\le1/2$, the algorithm takes $\varepsilon$ as input and reads the edges once in uniformly random order. On every run it uses at most $g(\lceil1/\varepsilon\rceil)n(\log_2(n+2))^c$ working bits and returns a matching $M$ of $G$. Over the edge order and the algorithm’s coins,
--
--
--   $$
--   \Pr\bigl[|M|\ge(1-\varepsilon)\nu(G)\bigr]\ge2/3.
--   $$
--
--   G is any fixed simple undirected graph on a known labelled vertex set [n]. Its m distinct edges arrive once each in a uniformly random permutation, independently of the algorithm’s coins. The adversary may choose G but not condition the stream order on those coins. The algorithm receives $n$ in binary and the numerator and positive denominator of the reduced fraction $\varepsilon$ on separate read-only binary inputs. It reads edges sequentially without rewinding, and outputs an actual edge set M after the final edge. A matching has no two edges sharing a vertex; $\nu(G)$ is the largest matching cardinality.
--
--   Space includes stored edge endpoints, counters, retained random bits, and the final output buffer. The output must be a valid matching on every run; the approximation may fail with probability at most 1/3, over both permutation and internal randomness. All copies of the read-only parameters retained in working memory count toward the space bound. The program, the space coefficient function $g$ and the logarithmic exponent $c$ are fixed before the accuracy and graph are chosen. No polynomial dependence on $1/\varepsilon$ is demanded, and no processing-time target beyond termination is imposed. Thus the question is about space at each fixed positive accuracy, not an exact matching algorithm obtained by setting $\varepsilon$ to 1/n at uniform near-linear cost.
--
--   Give a complete Lean-checked proof with one algorithm, one exponent $c$ and one computable bound $g$ satisfying the displayed guarantees on the entire domain, or prove the negation of that statement. A lower bound using a sequence $\varepsilon=\varepsilon(n)$ must rule out the permitted dependence on $\lceil1/\varepsilon\rceil$.
-- source:
--   TCS-7400, One-pass approximation scheme for random-order streaming matching, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7400. Sepehr Assadi; Soheil Behnezhad Beating Two-Thirds For Random-Order Streaming Matching, Main approximation theorem and near-perfect matching lower-bound regime. https://arxiv.org/abs/2102.07011. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Streams.lean (AtlasA.Stream.TCS7400).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS7400 :
    AtlasA.Stream.TCS7400 := by sorry
