-- Prove2me | Theorems.hex_93.hex_08.Thm_TCS500_Atlas_TCS0848
-- name    : TCS500.Atlas.TCS0848
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:36.702929+00:00
-- url     : https://prove2.me/theorems/930893ca-d98d-5fa7-83b6-56f9f806eac6
-- title:
--   Polynomial-query submodularity testing (TCS-0848)
-- statement:
--   Is there a uniform randomized one-sided-error tester for submodularity of arbitrary real-valued set functions using a number of value queries polynomial in the dimension and reciprocal distance? Precisely, do there exist one tester $A$ in the model below and integers $C,k\ge1$ such that, for every integer $n\ge1$, every rational $\varepsilon\in(0,1)$, and every function $f:2^{[n]}\to\mathbb R$, the algorithm $A^{f}(n,\varepsilon)$ halts and makes at most $C((n+1)/\varepsilon)^{k}$ value queries on every execution, accepts with probability one if $f$ is submodular, and rejects with probability at least $2/3$ if $d_0(f,\mathcal S_n)\ge\varepsilon$? The constants and program must work simultaneously for all parameters and functions.
--
--   Here $[n]=\{1,\ldots,n\}$, and $2^{[n]}$ is its set of all subsets, represented by their $n$-bit indicator vectors. The class $\mathcal S_n$ consists of all functions $g:2^{[n]}\to\mathbb R$ satisfying
--
--   $$
--   g(S)+g(T)\ge g(S\cap T)+g(S\cup T)\qquad(S,T\subseteq[n]).
--   $$
--
--    The distance is normalized Hamming distance on the full domain:
--
--   $$
--   d_0(f,\mathcal S_n)=\min_{g\in\mathcal S_n}2^{-n}\bigl|\{S\subseteq[n]:f(S)\ne g(S)\}\bigr|.
--   $$
--
--    This minimum exists because attainable disagreement counts form a nonempty subset of the finite set $\{0,\ldots,2^n\}$. It measures how many table entries change, regardless of the magnitudes of the changes. There is no promise of monotonicity, nonnegativity, bounded range, integrality or normalization at the empty set. The input supplies $n$ in binary and $\varepsilon$ as a ratio of positive binary integers; the full value table is accessible only through queries. One value query chooses a subset $S$ and returns the exact real number $f(S)$, at cost one. Queries may depend on earlier answers and random bits. To specify computation on these exact values, use a finite program with integer and bit-string work storage, real registers initialized by rational constants, exact real addition, subtraction, multiplication and division by nonzero values, and exact order/equality comparisons. Division by zero is forbidden. The program can request independent fair random bits and can copy queried real values into registers. There is no real-valued advice, noncomputable primitive or other oracle. Only value queries are charged; intervening computation and storage have no quantitative bound, but every execution must terminate after finitely many steps. Acceptance probabilities are over the independent random bits, for each fixed input function. Behavior is unrestricted when $0<d_0(f,\mathcal S_n)<\varepsilon$.
--
--   Give a complete Lean-checked proof of the existence of a tester with every guarantee in the formal statement, or a complete Lean-checked proof of its logical negation. A positive answer must cover arbitrary real-valued functions and all dimensions and proximity parameters with one finite program and fixed polynomial constants. A negative answer must exclude every such program and every fixed choice of polynomial constants, not only a particular local tester. A result for average value error, a restricted value range, a monotonicity promise, or a constant-dimensional grid does not settle this target.
-- source:
--   TCS-0848, Polynomial-query submodularity testing, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0848. C. Seshadhri Problem 37: Testing Submodularity, Bertinoro 2011 problem, main query-complexity question and explicit polynomial-in-dimension-and-reciprocal-distance question; saved revision oldid=648. Live direct fetch was intermittent; the previously saved full problem-page text was also inspected. https://sublinear.info/index.php?title=Open_Problems:37. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/ValueTests.lean (TCS500.Full.D.submodTest).

import Definitions.hex_93.hex_6b.Def_TCS500_D_Analysis

theorem TCS500.Atlas.TCS0848 :
    TCS500.Full.D.submodTest := by sorry
