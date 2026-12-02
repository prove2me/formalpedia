-- Prove2me | Theorems.hex_d7.hex_4e.Thm_QueueBandit_QUCB_lemma_17L
-- name    : QueueBandit.QUCB.lemma_17L
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:10:24.433697+00:00
-- url     : https://prove2.me/theorems/d74ee35d-76d4-5b24-b5ad-dd31fdc30ba4
-- title:
--   Lemma 17 (late window), p. 34 — refined regeneration bound: P[{B_u(t) > v_u(t)} ∩ ℰ₁' ∩ ℰ₂] ≤ 4/t³ + 2/t⁴
-- statement:
--   Throughout, $(\lambda,\mu)$ is an instance of the $U\times K$ switch satisfying Assumptions 1 and 2 (entries in $[0,1]$, unique optimal matching $k^*$, $\epsilon_u=\mu^*_u-\lambda_u>0$), $2\le K$ and $U\le K$, and $\mathbb P$ is the law of the system started from the stationary law $\pi_{(\lambda,\mu^*)}$ of Assumption 3. Run Q-UCB with any covering family and tie-breaking rules, fix $\beta>1$ and let $w(t)=t^{1-1/\beta}$,
--   $$v'_u(t)=\frac{6K}{\epsilon_u}w(t),\qquad v_u(t)=\frac{24\log t}{\epsilon_u^2}+\frac{60K}{\epsilon_u}\frac{v'_u(t)\log^2t}{t}.$$
--   Then for every $t$ with $w(t)/\log t\ge2/\epsilon_u$ and $v_u(t)+v'_u(t)\le t/2$,
--   $$\mathbb P\big[\{B_u(t)>v_u(t)\}\cap\mathcal E_1'\cap\mathcal E_2\big]\ \le\ \frac4{t^3}+\frac2{t^4}.$$
--
--   So in the late stage the current regenerative cycle of queue $u$ has length at most $v_u(t)=O(\log t/\epsilon_u^2+K^2w(t)\log^2t/(\epsilon_u^2t))$ with high probability, which is what makes the queue-regret decay.
--
--   **Formalization Note** Here $v_u(t)$ is the real number above and $B_u(t)>v_u(t)$ is compared in $\mathbb R$.
--
--   **Late-window variant.** This is Lemma 17 of the source with $\mathcal E_1$ replaced by the late-window event $\mathcal E_1'=\{\sum_{l=\lfloor(K-1)w(t)\rfloor+1}^{t}\sum_u\sum_{k\ne k^*_u}I_{uk}(l)=0\}$ (definition `QueueBandit_QUCB_E1late`). Under the stated hypotheses every window used in the proof starts after $(K-1)w(t)$, so the source argument applies unchanged. The variant is needed because the original event $\mathcal E_1$ of Lemma 11 need not be likely when $K$ is large.
-- source:
--   Krishnasamy, Sen, Johari and Shakkottai, arXiv:1604.06377v4, p. 34, Lemma 17; proof p. 34, (23)–(25); late-window variant with E_1 replaced by E_1' (window ((K-1)w(t), t])

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1
import Definitions.hex_4a.hex_25.Def_QueueBandit_QUCB_E1late

namespace QueueBandit.QUCB

theorem lemma_17L {U K : ℕ} (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K)
    (A : QUCBRule U K) (β : ℝ) (hβ : 1 < β) (u : Fin U) (t : ℕ)
    (hw : 2 / I.eps u ≤ w β t / Real.log t) (hv : I.v β u t + I.vPrime β u t ≤ (t : ℝ) / 2) :
    I.P.real ({ω | I.v β u t < (A.B I u t ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t) ≤
      4 / (t : ℝ) ^ 3 + 2 / (t : ℝ) ^ 4 := by sorry

end QueueBandit.QUCB
