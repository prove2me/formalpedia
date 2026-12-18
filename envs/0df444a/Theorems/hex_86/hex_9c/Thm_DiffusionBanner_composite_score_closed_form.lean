-- Prove2me | Theorems.hex_86.hex_9c.Thm_DiffusionBanner_composite_score_closed_form
-- name    : DiffusionBanner.composite_score_closed_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:35.54886+00:00
-- url     : https://prove2.me/theorems/869c34b1-c014-5ffd-81bf-db442aefb5ae
-- title:
--   Closed form (12) of the recursive n-agent composite score
-- statement:
--   For every number of agents $n\ge1$, all real weights $w^{(1)},w^{(2)},\dots$ and all conditional scores $S_i=s(x\mid c,c_{1:i})$ in a real vector space, the composite score $s_t^{(1:n)}(x)$ of the recursion (10)–(11) equals
--   $$s_t^{(1:n)}(x) = \Big(\prod_{i=1}^{n-1}w^{(i)}\Big)S_1 + \sum_{i=2}^{n}\Big(\prod_{j=1}^{n-i}w^{(j)}\Big)\big(1-w^{(n-i+1)}\big)S_i ,$$
--   empty products being $1$ and empty sums $0$. In particular this holds for the paper's normalized weights $w^{(i)}$ (p. 25).
--
--   Differences from the source:
--   - generalization: the normalized weights w^(i) computed from bids b_1 ≥ … ≥ b_n → arbitrary real weights w; reason: unrolling (10)–(11) uses no property of the weights; the paper's weights are an instance
--   - generalization: conditional scores s(x | c, c_{1:i}) → arbitrary vectors of a real module E; reason: (10)–(12) are linear combinations; the paper's scores are elements of such a module
--   - reading: n agents → every n ≥ 1; reason: s^(1:1) = s(x | c, c_1) is defined on p. 25, and (12) reads S_1 = S_1 at n = 1 with the empty-product and empty-sum conventions
-- source:
--   Sun, Huang, Zhu, Daras and Daskalakis, Diffusion Based Auctions for Multi-Winner Banner Ads, arXiv:2610.14473v1, Appendix B, Eq. (12), p. 25

import Mathlib
import Definitions.hex_0d.hex_a5.Def_DiffusionBanner_CompositeScore

namespace DiffusionBanner

open Finset

/-- **Closed form of the composite score, Eq. (12)** (Sun, Huang, Zhu, Daras and Daskalakis,
*Diffusion Based Auctions for Multi-Winner Banner Ads*, arXiv:2610.14473v1, Appendix B, closed
form of the composite score (Eq. (12)), p. 25).

For every number of agents `n ≥ 1`, all weights `w⁽¹⁾, w⁽²⁾, …` and all conditional scores
`S i = s(x | c, c_{1:i})` in a real module, the composite score defined by the recursion
(10)–(11) satisfies
`s_t^{(1:n)}(x) = (∏_{i=1}^{n−1} w⁽ⁱ⁾) S 1 + Σ_{i=2}^{n} (∏_{j=1}^{n−i} w⁽ʲ⁾)(1 − w^{(n−i+1)}) S i`.

**Formalization Note.**
* The identity is stated for arbitrary real weights; the paper's weights `normalizedWeight n b`
  (p. 25) are an instance, giving `bidCompositeScore n b S` (the paper's `s_t^{(1:n)}(x)`).
* 1-based indices as in the paper; empty products are `1` (the term `i = n` of the sum, and the
  first term at `n = 1`); empty sums are `0`. The natural-number differences `n - 1`, `n - i` and
  `n - i + 1` are taken with `1 ≤ n` and `2 ≤ i ≤ n`, so none is truncated.
* `n = 1` is included: `s^{(1:1)} = s(x | c, c_1)` is defined on p. 25 and (12) reads
  `S 1 = S 1` there. -/
theorem composite_score_closed_form {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (hn : 1 ≤ n) (w : ℕ → ℝ) (S : ℕ → E) :
    compositeScore n w S =
      (∏ i ∈ Icc 1 (n - 1), w i) • S 1 +
        ∑ i ∈ Icc 2 n, ((∏ j ∈ Icc 1 (n - i), w j) * (1 - w (n - i + 1))) • S i := by sorry

end DiffusionBanner
