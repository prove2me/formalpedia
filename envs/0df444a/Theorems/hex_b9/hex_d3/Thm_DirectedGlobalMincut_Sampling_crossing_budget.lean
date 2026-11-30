-- Prove2me | Theorems.hex_b9.hex_d3.Thm_DirectedGlobalMincut_Sampling_crossing_budget
-- name    : DirectedGlobalMincut.Sampling.crossing_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:35:49.656779+00:00
-- url     : https://prove2.me/theorems/b9d301cb-478a-45fc-bcbd-d82bc862384c
-- title:
--   Parameter choice: $\lambda/L+2^{-t}(n-1)<3/2$ for $L=4C/5$, $t=\lceil\log_2 16n\rceil$
-- statement:
--   The parameter choice in the proof of Theorem 1.1.
--
--   Let $n\ge1$, and let $\lambda>0$ be the rooted minimum-cut value. Suppose an approximate cut value $C$ satisfies $\lambda\le C\le\frac54\lambda$. Put $L=\frac45C$ and $t=\lceil\log_2(16n)\rceil$. Then
--
--   1. $L\le\lambda<\frac43L$;
--   2. the expected-crossing bound obtained after $t$ rounds of marginal contraction is below $\frac32$:
--   $$\frac{\lambda}{L}+2^{-t}(n-1)<\frac32 .$$
--
--   In the proof of Theorem 1.1, $q(e)=w_e/L$, so $q(\delta^-(S^*))=\lambda/L$. After $t$ rounds of Lemma 2.2, the number $X$ of tree arcs entering a fixed rooted minimum cut satisfies $\mathbb E[X]\le\lambda/L+2^{-t}(n-1)$. The bound $\mathbb E[X]<\frac32$ then gives $\Pr[X=1]>\frac12$.
--
--   **Formalization Note** $\lceil\log_2(16n)\rceil$ is `Nat.clog 2 (16 * n)`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Proof of Theorem 1.1, p. 3: 'find a rooted cut of weight C with lambda <= C <= 5 lambda/4 ... Set L = 4C/5, so L <= lambda < 4L/3' and 'let t = ceil(log2(16n)) ... E[X] <= q(delta^-(S*)) + 2^{-t}(n-1) = lambda/L + 2^{-t}(n-1) < 3/2'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
namespace DirectedGlobalMincut.Sampling

theorem crossing_budget (n : ℕ) (hn : 1 ≤ n) (lam C : ℝ) (hlam : 0 < lam) (h1 : lam ≤ C)
    (h2 : C ≤ 5 * lam / 4) :
    4 * C / 5 ≤ lam ∧ lam < 4 * (4 * C / 5) / 3 ∧
      lam / (4 * C / 5) + (1 / 2 : ℝ) ^ Nat.clog 2 (16 * n) * ((n : ℝ) - 1) < 3 / 2 := by sorry

end DirectedGlobalMincut.Sampling
