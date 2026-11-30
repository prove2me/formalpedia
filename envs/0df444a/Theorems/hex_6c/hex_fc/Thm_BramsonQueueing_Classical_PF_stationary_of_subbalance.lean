-- Prove2me | Theorems.hex_6c.hex_fc.Thm_BramsonQueueing_Classical_PF_stationary_of_subbalance
-- name    : BramsonQueueing.Classical.PF.stationary_of_subbalance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:08:59.443812+00:00
-- url     : https://prove2.me/theorems/6cfc1f62-3139-4ec2-9186-1c42b5450e8c
-- title:
--   Sub-balance implies stationarity for a regular minimal chain
-- statement:
--   Let $S$ be a countable state space and let $q(x,y)\in[0,\infty]$ be jump rates on $S$ (diagonal entries are ignored). Write $q(x)=\sum_{y\neq x}q(x,y)$ for the exit rate and $P_t(x,y)$ for the **minimal** transition function, i.e. the sum over $n\ge 0$ of the probabilities of reaching $y$ from $x$ in exactly $n$ jumps by time $t$, built from exponential holding times by the first-jump recursion.
--
--   Assume that the process is regular: every exit rate is finite and $\sum_y P_t(x,y)=1$ for all $x$ and $t\ge 0$ (no explosion). Let $\pi$ be a probability on $S$, $\sum_x \pi(x)=1$, satisfying the sub-balance inequalities
--
--   $$\sum_{x\neq y}\pi(x)\,q(x,y)\;\le\;\pi(y)\,q(y)\qquad\text{for all }y\in S.$$
--
--   Then $\pi$ is stationary:
--
--   $$\sum_{x}\pi(x)\,P_t(x,y)=\pi(y)\qquad\text{for all }t\ge 0,\ y\in S.$$
--
--   This is the step in Bramson's proof of Proposition 2.6 (and of Theorems 2.7, 2.8, 2.11) which passes from the balance equations (2.10) to stationarity of the Markov process; it holds for unbounded rates provided the process does not explode.
--
--   **Formalization Note** `Stationary q π` is the platform definition: normalization plus invariance under `transition q t` for every $t\ge 0$. `offRate` removes diagonal entries and `exitRate q y` is the sum of off-diagonal rates.
-- source:
--   Bramson, Stability of Queueing Networks (LNM 1950, 2008), Ch. 2, balance equations (2.10) p. 23 and proof of Proposition 2.6, printed p. 26 / PDF p. 34

import Definitions.hex_e6.hex_f9.Def_BramsonQueueing_Classical_CountableProcess

open scoped NNReal ENNReal
namespace BramsonQueueing.Classical

theorem PF.stationary_of_subbalance {S : Type*} [Countable S]
    (q : S → S → ℝ≥0∞) (π : S → ℝ≥0∞)
    (hreg : Regular q) (hnorm : ∑' x, π x = 1)
    (hbal : ∀ y, ∑' x, π x * offRate q x y ≤ π y * exitRate q y) :
    Stationary q π := by sorry

end BramsonQueueing.Classical
