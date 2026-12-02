-- Prove2me | Theorems.hex_a3.hex_e2.Thm_QueueBandit_QUCB_lemma_11L_counts
-- name    : QueueBandit.QUCB.lemma_11L_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:34:29.294163+00:00
-- url     : https://prove2.me/theorems/a3e278c2-654a-5c8c-a353-373db20eaedc
-- title:
--   Lemma 11, event (6): Chernoff lower bound on link sample counts
-- statement:
--   This is the Chernoff step behind event (6) in the proof of Lemma 11 of the source: every link is sampled often enough by the explore schedule of Q-UCB.
--
--   Let $(\lambda,\mu)$ be an instance of the $U\times K$ switch, let $\mathbb P$ be the law of the system, and run Q-UCB with any covering explore family $\mathcal X=\{X_0,\dots,X_{K-1}\}$ and any tie-breaking rules. For a link $(u,k)$ let $N_{uk}(n)$ be the number of slots among $1,\dots,n$ in which server $k$ was assigned to queue $u$, and let $p_j=\min\{1,3K\log^2 j/j\}$ be the explore probability of slot $j$. Then for every $a\in\mathbb R$ and every $\theta\ge 0$,
--
--   $$\mathbb P\big[N_{uk}(n)\le a\big]\ \le\ \exp\Big(\theta a-(1-e^{-\theta})\sum_{j=1}^{n}\frac{p_j}{K}\Big).$$
--
--   In the source, a link $(u,k)$ is covered by some explore matching $X_c$. Every slot that explores with $X_c$ samples $(u,k)$, and these slots form independent Bernoulli trials with success probabilities $p_j/K$. The displayed inequality is the Chernoff lower-tail bound for their number, which the source uses in (10) to show that every link is sampled at least on the order of $\log^3$ times.
-- source:
--   Krishnasamy, Sen, Johari and Shakkottai, arXiv:1604.06377v4, pp. 25–26, proof of Lemma 11, event (6) and bound (10)

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1

namespace QueueBandit.QUCB

theorem lemma_11L_counts {U K : ℕ} (I : Instance U K) (A : QUCBRule U K) (u : Fin U)
    (k : Fin K) (n : ℕ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    I.P.real {ω | ((A.hist I n ω).count u k : ℝ) ≤ a} ≤
      Real.exp (θ * a - (1 - Real.exp (-θ)) * ∑ j ∈ Finset.Icc 1 n, exploreProb K j / K) := by sorry

end QueueBandit.QUCB
