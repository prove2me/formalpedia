-- Prove2me | Theorems.hex_8a.hex_95.Thm_ProperEqExtensive_Sec4_thm_4_2_part1_chain
-- name    : ProperEqExtensive.Sec4.thm_4_2_part1_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:59:30.400052+00:00
-- url     : https://prove2.me/theorems/8a955843-50fb-5007-a14f-05f35e0df02f
-- title:
--   Theorem 4.2(1) chain: $x^*[\sigma]\le\hat\varepsilon|S_\sigma|\lambda(s^{\sigma'})\le\varepsilon x^*[\sigma']$
-- statement:
--   Let $S_\sigma$ be a finite set of pure strategies with $|S_\sigma|\le N$, $\lambda$ a weight function, and $s^{\sigma'}$ a pure strategy with $\lambda(s^{\sigma'})\ge0$. Let $\hat\varepsilon\ge0$ satisfy $N\hat\varepsilon\le\varepsilon$. Suppose
--
--   1. $\lambda(s_\sigma)\le\hat\varepsilon\,\lambda(s^{\sigma'})$ for every $s_\sigma\in S_\sigma$;
--   2. $\lambda(s^{\sigma'})\le x^*[\sigma']$.
--
--   Then
--
--   $$\sum_{s_\sigma\in S_\sigma}\lambda(s_\sigma)\ \le\ \varepsilon\,x^*[\sigma'] .$$
--
--   This is the chain proving the first statement of Theorem 4.2 (every $\hat\varepsilon$-proper best response is an $\varepsilon$-sequentially proper best response):
--
--   $$x^*[\sigma]=\sum_{s_\sigma\in S_\sigma}\lambda(s_\sigma)\le\hat\varepsilon\,|S_\sigma|\,\lambda(s^{\sigma'})\le\hat\varepsilon\,|S|\,x^*[\sigma']\le\varepsilon\,x^*[\sigma'] .$$
--
--   Here $u^*(\sigma)<u^*(\sigma')$, and $s^{\sigma'}\in S_{\sigma'}$ is strictly better than every strategy through $\sigma$. Hypothesis 1 is then the $\hat\varepsilon$-proper condition, and hypothesis 2 holds because $s^{\sigma'}$ plays to $\sigma'$. The last step uses $N\hat\varepsilon\le\varepsilon$ with $N=|S|$, which holds for $\hat\varepsilon=\varepsilon^{N+1}/(8N^2d)$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 4.2, first statement (displayed chain), p. 11 (PDF p. 13).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem thm_4_2_part1_chain {E : Type} (Sσ : Finset E) (lam : E → ℝ) (s0 : E) (N : ℕ)
    (ε εh xσ' : ℝ) (hεh0 : 0 ≤ εh) (hl0 : 0 ≤ lam s0) (hcard : Sσ.card ≤ N)
    (h : ∀ s ∈ Sσ, lam s ≤ εh * lam s0) (h0 : lam s0 ≤ xσ') (hN : (N : ℝ) * εh ≤ ε) :
    ∑ s ∈ Sσ, lam s ≤ ε * xσ' := by sorry

end ProperEqExtensive.Sec4
