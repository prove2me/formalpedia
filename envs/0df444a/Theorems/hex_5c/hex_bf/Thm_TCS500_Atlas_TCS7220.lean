-- Prove2me | Theorems.hex_5c.hex_bf.Thm_TCS500_Atlas_TCS7220
-- name    : TCS500.Atlas.TCS7220
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:38.644709+00:00
-- url     : https://prove2.me/theorems/5cbfc1c4-4417-54bd-96df-7e00f5d7e711
-- title:
--   Truly subquadratic \((1+\varepsilon)\)-approximation of edit distance (TCS-7220)
-- statement:
--   For every fixed rational $\varepsilon\in(0,1)$, do there exist real constants $\delta_\varepsilon\in(0,1)$, $K_\varepsilon>0$ and one uniform classical randomized algorithm $A_\varepsilon$ such that, for every integer $n\geq1$ and every pair of length-$n$ strings $x,y$, every execution uses at most $K_\varepsilon(n+2)^{2-\delta_\varepsilon}$ word-RAM instructions and its integer output $D$ satisfies
--
--
--   $$
--   \Pr\bigl[\operatorname{ED}(x,y)\leq D\leq(1+\varepsilon)\operatorname{ED}(x,y)\bigr]\geq\frac23?
--   $$
--
--
--   The distance is unit-cost Levenshtein distance, the alphabet and computational model are specified below, and probability is over independent internal random bits for each fixed input pair.
--
--   The stronger almost-linear milestone asks for the same approximation and per-input success probability on strings of arbitrary lengths with total $N=|x|+|y|\ge2$ over $\{0,\ldots,N^2+1\}$. For each fixed accuracy a single algorithm must run in $N^{1+o(1)}$ worst-case time. This also gives the truly subquadratic guarantee on equal-length inputs.
--
--   The input consists of $n\geq1$ and two explicit arrays $x,y\in\Sigma_n^n$, where $\Sigma_n=\{0,1,\ldots,n^2+1\}$. Each symbol occupies one word. The arrays and length are stored in consecutive input cells. Binary and any fixed alphabet are included, after relabeling the symbols. No compressed representation, access oracle, prior preprocessing or input distribution is supplied.
--
--   The distance $\operatorname{ED}(x,y)$ is the minimum number of edits in a sequence transforming $x$ into $y$, where one edit inserts one symbol of $\Sigma_n$, deletes one symbol, or substitutes one symbol for another. Each costs one, and an equal-symbol match costs zero. Intermediate strings may have different lengths. There are no block edits, transpositions, symbol weights or affine gap penalties. In particular, a substitution costs one rather than an insertion plus a deletion. The minimum is an integer between zero and $n$.
--
--   For each fixed accuracy, the algorithm may choose a fixed integer $B_\varepsilon\geq3$ and uses words of
--
--
--   $$
--   w=B_\varepsilon\lceil\log_2(n+2)\rceil
--   $$
--
--
--   bits. Words represent unsigned integers modulo $2^w$; memory is addressed by words, and all non-input cells start at zero. The program is a finite list of instructions and integer constants independent of $n,x,y$. One instruction can read or write one word, compare words, branch, perform a bitwise Boolean operation, shift a word, add, subtract or multiply modulo $2^w$, or compute an integer quotient or remainder with a nonzero divisor. Shifts discard overflow and fill with zeros; a shift by at least $w$ returns zero. Address arithmetic has the same cost. Larger integers require several words and several charged instructions. A fresh independent fair random bit costs one instruction. All preprocessing, random draws and output writing are charged; no arbitrary-precision, oracle, advice or quantum instruction is available. The bound in the statement holds on every random-bit sequence, including executions with an incorrect answer, and forces termination.
--
--   The output is an integer written in signed binary notation. A successful execution must satisfy the displayed interval; a failed execution may output an integer outside it. Only the estimate is required, not a sequence of edits. Success must hold separately on every input pair, including identical strings and pairs at distance one. No additive error term is allowed.
--
--   The accuracy $\varepsilon$ is fixed before choosing the algorithm, the word-size constant, the exponent saving and the runtime constant. They may all depend on $\varepsilon$, but never on $n$ or the strings. Thus the order is $\forall\varepsilon\;\exists A_\varepsilon,B_\varepsilon,\delta_\varepsilon,K_\varepsilon\;\forall n,x,y$. No one positive exponent saving must work for all accuracies. The accuracy is not a varying input to a common algorithm, and no effective procedure generating these algorithms, or bound polynomial in $1/\varepsilon$, is required. The term truly subquadratic means the positive saving $\delta_\varepsilon$ remains fixed as $n$ grows; savings such as a fixed power of $\log n$ do not suffice.
--
--   Give a complete, mathematically correct proof checked in Lean of the full existence statement for every fixed rational accuracy, or of its logical negation. A negative answer must prove that for some fixed rational $\varepsilon\in(0,1)$, no permitted randomized algorithm and word-size constant achieve the per-input multiplicative guarantee with any positive fixed exponent saving and any fixed runtime constant. A deterministic lower bound alone does not rule out the stated randomized algorithms. A conditional lower bound settles only the corresponding conditional claim unless its hypothesis is also proved. One fixed coarse approximation factor, a bound with only a subpolynomial saving from quadratic time, an expected-time guarantee alone, or a theorem for restricted input pairs is insufficient. This is an algorithm-existence target with the stated relative accuracy, not a numerical target with a separate additive tolerance. The two running-time milestones are tracked on one card. The benchmark scores the truly subquadratic guarantee.
-- source:
--   TCS-7220, Truly subquadratic \((1+\varepsilon)\)-approximation of edit distance, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7220. Aviad Rubinstein Approximating Edit Distance, Author’s research exposition, 20 July 2018. Open question 2 explicitly asks for truly subquadratic or near-linear near-exact approximation; the distinct Open question 1 has a May 2020 update. Both checked; algorithm sketches omitted from this card. https://theorydish.blog/2018/07/20/approximating-edit-distance/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/WordStrings.lean (TCS500.Full.D.nearExactEdit).

import Definitions.hex_23.hex_24.Def_TCS500_D_Strings

theorem TCS500.Atlas.TCS7220 :
    TCS500.Full.D.nearExactEdit := by sorry
