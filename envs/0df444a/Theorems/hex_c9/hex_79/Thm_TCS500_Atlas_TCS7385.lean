-- Prove2me | Theorems.hex_c9.hex_79.Thm_TCS500_Atlas_TCS7385
-- name    : TCS500.Atlas.TCS7385
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:32.065777+00:00
-- url     : https://prove2.me/theorems/c979e196-48ee-565a-964f-00bcd7e3b4f1
-- title:
--   Efficient black-box testing of high-dimensional convexity (TCS-7385)
-- statement:
--   For each fixed rational $\varepsilon\in(0,1/2)$, is there a randomized adaptive membership-query tester that, for every dimension $n$ and every Borel set $S\subseteq\mathbb R^n$, distinguishes convexity from Gaussian distance at least $\varepsilon$ to every convex set using at most $C_\varepsilon n^{c_\varepsilon}$ queries and with error probability at most $1/3$ on each promised input? This is ordinary two-sided testing, not tolerant testing.
--
--   The standard Gaussian measure $\gamma_n$ has density $(2\pi)^{-n/2}\exp(-\|x\|_2^2/2)$ on $\mathbb R^n$. A set $K$ is convex if $(1-t)x+ty\in K$ for every $x,y\in K$ and $t\in[0,1]$. Its distance from $S$ is the Gaussian measure of the symmetric difference, $\gamma_n(S\triangle K)$. Define distance to convexity as the infimum of this quantity over Borel convex sets $K$, including the empty set and all of $\mathbb R^n$.
--
--   An oracle returns the exact bit $1_S(x)$ for a requested point $x$. Queries can be chosen adaptively. The query model is an information model over exact real points: a randomized decision tree may choose points by measurable functions of its internal randomness and previous answer bits, with arbitrary measurable computation free. Independent Gaussian random points can be generated internally, but obtaining their membership labels costs queries. There is no oracle supplying samples conditioned on membership in $S$, a boundary, a separation hyperplane or a finite description of the set.
--
--   The tester must accept every convex input with probability at least $2/3$, and reject every input whose distance to convexity is at least $\varepsilon$ with probability at least $2/3$. Either output is allowed in the gap. Success probability is over its internal randomness on each fixed oracle, and the query bound is worst-case over oracles and random choices. Both false acceptance and false rejection are permitted. Constants and the polynomial degree may depend on the fixed accuracy but not on dimension or the set. This is an oracle-query claim, not a polynomial bound on finite-precision arithmetic or point representation.
--
--   Restricting to Borel inputs makes all measures and probabilities defined; the source's arbitrary measurable-set formulation is interpreted with this regularity convention. A tolerant tester would also have to accept nonconvex sets close to convexity. That additional promise is not required here.
--
--   Give a complete Lean-checked affirmative proof of a family of testers with the stated polynomial query bounds for every fixed accuracy, or a complete Lean-checked refutation. A refutation must exclude adaptive two-sided testers, not only one-sided or nonadaptive procedures. A sample-only lower bound or a tolerant-testing lower bound is insufficient. A theorem about query count alone need not prove a comparable bound on all arithmetic operations.
-- source:
--   TCS-7385, Efficient black-box testing of high-dimensional convexity, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7385. Xi Chen; Anindya De; Shivam Nadimpalli; Rocco A. Servedio; Erik Waingarten Lower Bounds for Convexity Testing, Full version 1 introduction, Theorems 1–3 and §2 property-testing definitions; SODA 2025. https://arxiv.org/abs/2410.17958. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/ContinuousTests.lean (TCS500.Full.D.gaussianConvex).

import Definitions.hex_93.hex_6b.Def_TCS500_D_Analysis

theorem TCS500.Atlas.TCS7385 :
    TCS500.Full.D.gaussianConvex := by sorry
