-- Prove2me | Theorems.hex_60.hex_5e.Thm_TCS500_Atlas_TCS7298
-- name    : TCS500.Atlas.TCS7298
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:32.539743+00:00
-- url     : https://prove2.me/theorems/605e7f15-0bc6-54ec-9a96-86009c0e0aff
-- title:
--   Constant-factor entrywise \(\ell_1\) rank-\(k\) approximation with variable \(k\) (TCS-7298)
-- statement:
--   Do a uniform randomized polynomial-bit-time algorithm $A$ and an absolute constant $C\ge1$ exist such that, for every rational matrix $M\in\mathbb{Q}^{m\times n}$ and input integer $0\le k\le\min(m,n)$, $A$ returns rational factors $U\in\mathbb{Q}^{m\times k}$, $V\in\mathbb{Q}^{k\times n}$ satisfying
--
--   $$
--   \|M-UV\|_1\le C\operatorname{OPT}_k(M),\qquad \operatorname{OPT}_k(M)=\min_{\substack{B\in\mathbb{R}^{m\times n}\\\operatorname{rank}(B)\le k}}\|M-B\|_1,
--   $$
--
--    with probability at least $2/3$ on every input?
--
--   $m,n\ge 1$; dimensions, k and each signed rational numerator and positive denominator are explicitly encoded in binary. The input length N counts the whole dense matrix description. $\|W\|_1=\sum_{i=1}^{m}\sum_{j=1}^{n}|W_{ij}|$ is the entrywise norm; rank is matrix rank over $\mathbb{R}$. The optimum is over all real $m\times n$ matrices of rank at most k and is attained, since a minimizing sequence can be confined to a bounded closed sublevel set. The output consists of binary rational entries of U and V; for $k=0$ their product denotes the zero matrix. There is a single polynomial P such that A halts within $P(N)$ Turing-machine steps on every input and every random tape, including the time to write its factors. Therefore the factors have polynomial total encoded length; no unit-cost exact real arithmetic or implicit algebraic-number oracle is available. The approximation factor C and polynomial exponent are independent of m,n,k and entry magnitudes. The probability is over independent fair algorithm coins for each fixed input. Only the displayed multiplicative error is allowed. In particular, when $\operatorname{rank}(M)\le k$ and $\operatorname{OPT}_{k}(M)=0$, success requires exact equality $UV=M$. When the optimum is positive the output need not be an exact real minimizer: the task asks for rational factors meeting the constant-factor inequality. This is the explicit rational bit-model completion of the imported approximation question, not a claim that optimal real factors are rational or efficiently computable.
--
--   Provide a Lean proof that such an algorithm and absolute factor exist with the stated uniform bit bounds, or a Lean proof of their nonexistence. A factor depending on the rank, a polynomial exponent depending on the rank, output rank above the requested rank, or uncharged exact-real computation does not meet this criterion.
-- source:
--   TCS-7298, Constant-factor entrywise \(\ell_1\) rank-\(k\) approximation with variable \(k\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7298. Frank Ban; Vijay Bhattiprolu; Karl Bringmann; Pavel Kolev; Euiwoong Lee; David P. Woodruff A PTAS for ℓp-Low Rank Approximation, Entrywise ℓ₁ low-rank approximation; compare later fixed-k approximation schemes. https://epubs.siam.org/doi/10.1137/1.9781611975482.47. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Optimization.lean (Atlas500.B.tcs7298).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS7298 :
    Atlas500.B.tcs7298 := by sorry
