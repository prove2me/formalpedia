-- Prove2me | Theorems.hex_92.hex_25.Thm_TCS500_Atlas_TCS1573
-- name    : TCS500.Atlas.TCS1573
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:23.840984+00:00
-- url     : https://prove2.me/theorems/92256098-d6a6-5981-a61e-162ae1e50518
-- title:
--   NP-hardness of improper learning of \(\mathrm{P}/\mathrm{poly}\) (TCS-1573)
-- statement:
--   Is there an integer $a\ge1$ such that, for every integer $b\ge a$, there are an integer $r\ge1$ and a uniform randomized polynomial-time oracle reduction $R_b$ which decides SAT with success probability at least $2/3$ using the following agnostic circuit-learning oracle? A query is a Boolean sampling circuit producing a distribution $D$ on $\{0,1\}^{m}\times\{0,1\}$. Every oracle reply must be a circuit $h$ of size at most $(m+1)^{b}$ satisfying
--
--   $$
--   L_D(h)\le\min_{g\in\operatorname{SIZE}_{m}((m+1)^{a})}L_D(g)+(m+1)^{-r}.
--   $$
--
--    The reduction must succeed for every sequence of valid replies. The exponent $r$, reduction and its running-time polynomial may depend on $b$, but not on the SAT instance. No cryptographic or unproved complexity assumption is part of the target. This selects the source's agnostic, efficiently samplable-distribution reduction formulation.
--
--   A Boolean circuit is an explicitly listed directed acyclic graph with named input wires, constant zero and one wires, fan-in-two AND and OR gates, fan-in-one NOT gates, and named output wires. Its size is its number of noninput gates, including constant gates. Gate types and predecessor indices are encoded in binary in topological order; all input and output counts are explicit. Write $\operatorname{SIZE}_{m}(s)$ for the binary functions on $m$ input bits computed by one-output circuits with at most $s$ gates. A language is in $\mathrm{P}/\mathrm{poly}$ if its restriction to each input length is computed by a circuit family with polynomial size; those circuits need not be generated uniformly.
--
--   A sampling-circuit query has some number $q\ge0$ of random input bits and $m+1$ output bits, with $m\ge1$. Uniform independent bits in $\{0,1\}^{q}$ induce the joint distribution $D$; the first $m$ outputs are the example and the last is its label. Labels may be noisy and need not be realizable by a small circuit. The risk is $L_D(h)=\Pr_{(x,y)\sim D}[h(x)\ne y]$. The oracle returns the full description of a predictor satisfying the displayed excess-risk guarantee. An answer always exists because the smaller comparator family is finite, contains constant functions, and is included in the allowed output family. The oracle itself has no computational restriction. It may select different valid circuits based on the query history; the reduction must work for all such selections, not only for a favorable learning rule.
--
--   The reduction is a randomized multitape Turing machine using independent fair bits. For each fixed $b$, one polynomial in the SAT input bit length bounds its running time on every random tape and response history, counting construction of all sampling circuits and reading all reply descriptions; oracle computation is uncharged. Queries may be adaptive and may have different $m,q$. In particular, the entire sampling circuit and every reply must have polynomial encoding length in the reduction's input length. The reduction may inspect hypothesis descriptions and evaluate them; it has no additional oracle or advice. SAT uses an explicit syntax-tree encoding of AND, OR and NOT formulas, with malformed encodings rejected. Probability of a correct SAT answer is over the reduction's coins, for each fixed input and each valid response policy.
--
--   Give a complete mathematically correct Lean-checked proof that such an exponent $a$ and reductions exist, or a proof of the negation. A positive answer must cover every polynomial output-size exponent $b\ge a$, allowing the stated dependence of the reduction on $b$. Hardness only when the predictor is restricted to the target size, or only under an additional cryptographic assumption, does not suffice. A negative answer must rule out the displayed family of reductions, not merely one restricted reduction technique.
-- source:
--   TCS-1573, NP-hardness of improper learning of \(\mathrm{P}/\mathrm{poly}\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-1573. Halley Goldberg; Valentine Kabanets Witness Encryption and NP-Hardness of Learning, Definition 28 specifies reductions to agnostic circuit learning over sampling-circuit distributions; Lemma 33 relates computational gap learning; Sections 3.4 and 4 discuss stronger reductions and the remaining improper-learning problem. https://doi.org/10.4230/LIPIcs.CCC.2025.34. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Adaptive.lean (Atlas500.B.tcs1573).

import Definitions.hex_a5.hex_52.Def_TCS500_B_Query

theorem TCS500.Atlas.TCS1573 :
    Atlas500.B.tcs1573 := by sorry
