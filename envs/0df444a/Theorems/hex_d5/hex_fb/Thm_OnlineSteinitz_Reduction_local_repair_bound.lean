-- Prove2me | Theorems.hex_d5.hex_fb.Thm_OnlineSteinitz_Reduction_local_repair_bound
-- name    : OnlineSteinitz.Reduction.local_repair_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:21.971973+00:00
-- url     : https://prove2.me/theorems/d5fb94c0-56e3-4ab5-a2b5-f05277526ce3
-- title:
--   Quota repair at one node: count identity and split-error bounds in any norm
-- statement:
--   Let $E$ be a real normed space, $m\ge 0$, and let $(x_1,\varepsilon_1),\dots,(x_m,\varepsilon_m)$ be vectors with $\|x_i\|\le 1$ and proposed signs ($+1$ = left). Let $\hat\varepsilon_i$ be the quota-repaired routing signs, with left capacity $m_L=\lceil m/2\rceil$ and right capacity $\lfloor m/2\rfloor$. Put $S=\sum_i\varepsilon_ix_i$, $q=\sum_i\varepsilon_i$, $\mu=\frac1m\sum_ix_i$, $Y=\sum_i\varepsilon_i(x_i-\mu)$, and let
--   $$\operatorname{err}=\sum_{i:\hat\varepsilon_i=+1}x_i-\frac{m_L}{m}\sum_ix_i .$$
--   Then
--
--   1. exactly $m_L$ vectors are routed left, and the repaired record keeps the proposals unchanged;
--   2. $\displaystyle \|\operatorname{err}\|\le\frac{\|S\|+|q|}{2}+\mathbf 1_{\{m\text{ odd}\}}$;
--   3. $\displaystyle \Big\|\operatorname{err}-\tfrac12Y\Big\|\le|q|+1$.
--
--   Item 2 is inequality (2.10) in the proof of Theorem 2.1 (i); item 3 is the remainder bound $\|R\|\le|q|+1$ of Lemma 2.3, here in an arbitrary norm.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, Lemma 2.3 and its proof, equation (2.9) (pp.8–9); inequality (2.10) (p.9)

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem local_repair_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (props : ProposalHistory E) (hlen : props.length = m)
    (hx : ∀ e ∈ props, ‖e.1‖ ≤ 1) :
    leftCount (repair m props) = leftSize m ∧
      proposedHistory (repair m props) = props ∧
      ‖localError m (repair m props)‖ ≤
        (‖signedVector props‖ + |signedCount props|) / 2 + (if Odd m then 1 else 0) ∧
      ‖localError m (repair m props) - (1 / 2 : ℝ) • centeredSum (repair m props)‖ ≤
        |signedCount props| + 1 := by sorry

end OnlineSteinitz.Reduction
