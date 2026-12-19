-- Prove2me | Theorems.hex_8b.hex_f4.Thm_ProperEqExtensive_L41_order_step
-- name    : ProperEqExtensive.L41.order_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:01:11.166172+00:00
-- url     : https://prove2.me/theorems/8bf4e9ae-cbaf-5caf-b396-f48851f1f379
-- title:
--   Lemma 4.1: $x^*[\sigma]\le\hat\varepsilon^{k}$, $x^*[\sigma']\ge\frac12\hat\varepsilon^{k'}$, $k'<k$ $\Rightarrow$ $x^*[\sigma]\le\varepsilon x^*[\sigma']$
-- statement:
--   Let $0\le\hat\varepsilon\le1$ and $2\hat\varepsilon\le\varepsilon$, and let $k,k'\in\mathbb N$ with $k'<k$. If two sequences $\sigma,\sigma'$ satisfy
--
--   $$x^*[\sigma]\le\hat\varepsilon^{\,k},\qquad x^*[\sigma']\ge\tfrac12\,\hat\varepsilon^{\,k'},$$
--
--   then
--
--   $$x^*[\sigma]\ \le\ 2\hat\varepsilon\,x^*[\sigma']\ \le\ \varepsilon\,x^*[\sigma'] .$$
--
--   This is the last step of the proof of Lemma 4.1. In that construction every entry has the form $x^*[\sigma]=\hat\varepsilon^{k}-\sum_{k'\in S}\hat\varepsilon^{k'}$, with all $k'\in S$ larger than $k$, so $x^*[\sigma]\le\hat\varepsilon^{k}$. The geometric-tail bound gives $x^*[\sigma]\ge\frac12\hat\varepsilon^{k}$. When $u^*(\sigma)<u^*(\sigma')$ the index of $\sigma$ in the descending order exceeds that of $\sigma'$. "Therefore, if $u^*(\sigma)<u^*(\sigma')$, then we have $x^*[\sigma]\le2\hat\varepsilon\cdot x^*[\sigma']$, and taking $\hat\varepsilon=\min\{\epsilon/2,1/3\}$ completes the proof."
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.1, last two sentences of the first paragraph, p. 10 (PDF p. 12).

import Mathlib

namespace ProperEqExtensive.L41

theorem order_step (k k' : ℕ) (hk : k' + 1 ≤ k) (ε εh xσ xσ' : ℝ) (h0 : 0 ≤ εh) (h1 : εh ≤ 1)
    (hx : xσ ≤ εh ^ k) (hx' : εh ^ k' / 2 ≤ xσ') (h2 : 2 * εh ≤ ε) : xσ ≤ ε * xσ' := by sorry

end ProperEqExtensive.L41
