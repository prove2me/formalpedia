-- Prove2me | Theorems.hex_55.hex_da.Thm_DirectedGlobalMincut_Sampling_oracle_reduction
-- name    : DirectedGlobalMincut.Sampling.oracle_reduction
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T05:13:03.297048+00:00
-- url     : https://prove2.me/theorems/55daef99-bf1a-4396-8ef7-cb873d44a261
-- title:
--   Theorem 1.1 (oracle reduction): exact directed mincut via $\tilde O(m)$ total max-flow size
-- statement:
--   This is the oracle form of Theorem 1.1: the reduction from directed global minimum cut to maximum flow, without the standalone runtime consequence.
--
--   Fix a polynomial-bound exponent $b\ge1$ and a confidence exponent $a\ge1$. There is one integer-RAM program $P$ (the published `CongruencyTU` machine with fair coins and a maximum-flow query instruction), together with constants $K>0$ and $k$, a word-width multiplier and a capacity exponent, all fixed before the input. They work for every input from the domain: a directed multigraph $G$ with $n\ge2$ vertices and $n\le m\le n^b$ arcs, with integer weights $1\le w_e\le W\le n^b$. Let
--
--   $$B=\lceil K\,m\,\log^k(2+n)\rceil .$$
--
--   The following hold for every maximum-flow oracle $O$ (any oracle returning an integral maximum flow on valid queries).
--
--   1. For every coin sequence, the run halts within $B$ steps. Its total cost, including query input and answer copying, is at most $B$, and so is the total size (vertices plus arcs) of all its maximum-flow queries. All registers have $O(\log n)$ bits, every query is a valid maximum-flow instance with polynomially bounded integral capacities, and the output encodes a nonempty proper vertex set.
--   2. The fraction of coin strings of length $B$ for which the output is a global minimum cut, $\min_S w(\delta^-(S))$ over nonempty proper $S$, is at least $1-n^{-a}$.
--
--   This is the paper's claim that directed minimum cut can be computed with high probability using maximum-flow computations of total size $\tilde O(m)$ plus $\tilde O(m)$ additional time. Combined with a fast maximum-flow solver, it gives the standalone almost-linear algorithm of the main theorem.
--
--   **Formalization Note** The statement is exactly the `ReductionCorrect` part of `FullMincutTarget`, quantified uniformly over the input domain.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Theorem 1.1 and its proof, pp. 1-3; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_27.hex_88.Def_DirectedGlobalMincut_Sampling_IntegerReduction

namespace DirectedGlobalMincut.Sampling

theorem oracle_reduction : ∀ b a : ℕ, 1 ≤ b → 1 ≤ a →
    ∃ (P : IntegerProgram) (K : ℝ) (k width exponent : ℕ), 0 < K ∧
      ∀ n m (G : Graph n m) W w, InputDomain b G W w →
        ReductionCorrect P K k width exponent a G W w := by sorry

end DirectedGlobalMincut.Sampling
