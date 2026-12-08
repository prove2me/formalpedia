-- Prove2me | Theorems.hex_b5.hex_9b.Thm_TCS500_Atlas_TCS7334
-- name    : TCS500.Atlas.TCS7334
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:06.420853+00:00
-- url     : https://prove2.me/theorems/b59b4037-31a1-56d6-a60f-7d2e2fb8dfee
-- title:
--   Strong SetDisjointness conjecture (TCS-7334)
-- statement:
--   Is the following statement true? For every admissible uniform static word-RAM data structure for SetDisjointness, with worst-case retained space $S(N)$ words and worst-case query time $T(N)$ steps, there exist constants $c>0$, $b\in\mathbb N$, and $N_0\ge2$ such that $S(N)T(N)^2\ge cN^2/(\log_2(N+2))^b$ for every integer $N\ge N_0$. For every integer $N\ge2$, the input is a list $A_1,\ldots,A_m$ of nonempty subsets of $[N]=\{1,\ldots,N\}$, with $1\le m\le N$ and total size $N=\sum_{i=1}^m|A_i|$. A query supplies indices $i,j\in[m]$ and must return whether $A_i\cap A_j=\varnothing$.
--
--   The input gives $N$, $m$, the lengths of the sets, and each set's elements explicitly as words, without repetitions within a set. Different listed sets may be equal. The indices of two stored sets are the whole query; there is no new query set. The case $i=j$ is allowed. Each admissible data structure is a fixed pair of finite programs, one for preprocessing and one for queries, working for every input size. The word length is $w=\lceil10\log_2(N+2)\rceil$. The sequential word RAM has word-sized registers and addressed memory cells; each read, write, comparison, branch, addition, subtraction, multiplication, division by a nonzero integer, Boolean bit operation, or logical shift costs one step. Arithmetic stored in a word is modulo $2^w$, and a shift by at least $w$ returns zero. Addresses fit in one word. Outputting the answer and all memory operations are charged.
--
--   Preprocessing must halt on every valid input and random execution, but its finite running time is unrestricted. Only the resulting stored representation is accessible to a query; the original input is not available for free. The representation includes all retained input-dependent tables, seeds, pointers and metadata. A query begins with its two indices, the input-size metadata and that representation, with no input-dependent private state inherited from earlier queries. It leaves the representation unchanged. Temporary query storage starts empty; accessing or filling it costs time. There is no advice, oracle, input-specific code, or uncharged precomputed table.
--
--   The two programs may generate independent uniformly random words in one step. For every fixed input and fixed valid query, the probability of the correct empty/nonempty answer, over preprocessing randomness and independent query randomness, is at least $2/3$. The query bound holds for every random outcome, including erroneous ones. Let $s(N)$ be the maximum retained word count over all valid inputs of total size exactly $N$ and preprocessing outcomes, and let $T(N)\ge1$ be the maximum query step count over those inputs, their produced representations, all valid queries and all query outcomes. These maxima are required to be finite. Use the saved card's space normalization $S(N)=\max\{N,s(N)\}$, and restrict to structures with $S(N)\le N^2$. Unused cells may be padded. All constants in the asserted bound may depend on the fixed programs, but not on $N$, the input family, or the query. The displayed bound is the precise meaning of $S(N)T(N)^2=\widetilde\Omega(N^2)$; it suppresses only fixed powers of a logarithm, not an arbitrary $N^{o(1)}$ factor.
--
--   Give a complete Lean-checked proof of the displayed universal lower bound or its logical negation in the specified model. A refutation must violate every admissible polylogarithmic lower-bound factor for one fixed admissible data structure; a fixed logarithmic improvement alone is not a refutation. The negation is an asymptotic assertion and need not have a finite counterexample. Results conditional on Strong SetDisjointness, or lower bounds only for preprocessing time, do not establish this lower bound.
-- source:
--   TCS-7334, Strong SetDisjointness conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7334. Isaac Goldstein; Tsvi Kopelowitz; Moshe Lewenstein; Ely Porat Conditional Lower Bounds for Space/Time Tradeoffs, arXiv v2, July 25, 2017: §2 Problem 1, p.5; Conjecture 3, p.6; §4.1 Lemma 1, p.10; polylogarithmic tilde convention in footnote 1, p.1. https://arxiv.org/abs/1706.05847. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/StaticData.lean (TCS500.Full.D.setDisjoint).

import Definitions.hex_23.hex_24.Def_TCS500_D_Strings

theorem TCS500.Atlas.TCS7334 :
    TCS500.Full.D.setDisjoint := by sorry
