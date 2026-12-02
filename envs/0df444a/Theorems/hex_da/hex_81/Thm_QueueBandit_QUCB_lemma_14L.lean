-- Prove2me | Theorems.hex_da.hex_81.Thm_QueueBandit_QUCB_lemma_14L
-- name    : QueueBandit.QUCB.lemma_14L
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:10:23.887136+00:00
-- url     : https://prove2.me/theorems/da811212-9edf-5ba9-9d0a-5894da6a78c6
-- title:
--   Lemma 14 (late window), p. 31 — first-cut regeneration bound: P[{B_u(t − v_u(t)) > v′_u(t)} ∩ ℰ₁' ∩ ℰ₂] ≤ 2/t³
-- statement:
--   Throughout, $(\lambda,\mu)$ is an instance of the $U\times K$ switch satisfying Assumptions 1 and 2 (entries in $[0,1]$, unique optimal matching $k^*$, $\epsilon_u=\mu^*_u-\lambda_u>0$), $2\le K$ and $U\le K$, and $\mathbb P$ is the law of the system started from the stationary law $\pi_{(\lambda,\mu^*)}$ of Assumption 3. Run Q-UCB with any covering family and tie-breaking rules, fix $\beta>1$, let $w(t)=t^{1-1/\beta}$, $v'_u(t)=\frac{6K}{\epsilon_u}w(t)$, and let $v_u$ be an arbitrary function of $t$ with natural values. Then for every $t$ with $w(t)/\log t\ge2/\epsilon_u$ and $v_u(t)+v'_u(t)\le t/2$,
--   $$\mathbb P\big[\{B_u(t-v_u(t))>v'_u(t)\}\cap\mathcal E_1'\cap\mathcal E_2\big]\ \le\ \frac2{t^3}.$$
--
--   In words: on the good events, queue $u$ has been empty within the last $v'_u(t)$ slots before time $t-v_u(t)$, except with probability $2/t^3$.
--
--   **Formalization Note** "Let $v_u$ be an arbitrary function": $v_u$ is taken natural-valued so that $t-v_u(t)$ is a time slot; the hypothesis $v_u(t)+v'_u(t)\le t/2$ guarantees that the natural subtraction does not truncate (paper.md slip 8). $B_u(\cdot)>v'_u(t)$ is compared in $\mathbb R$.
--
--   **Late-window variant.** This is Lemma 14 of the source with $\mathcal E_1$ replaced by the late-window event $\mathcal E_1'=\{\sum_{l=\lfloor(K-1)w(t)\rfloor+1}^{t}\sum_u\sum_{k\ne k^*_u}I_{uk}(l)=0\}$ (definition `QueueBandit_QUCB_E1late`). Under the stated hypotheses every window used in the proof starts after $(K-1)w(t)$, so the source argument applies unchanged. The variant is needed because the original event $\mathcal E_1$ of Lemma 11 need not be likely when $K$ is large.
-- source:
--   Krishnasamy, Sen, Johari and Shakkottai, arXiv:1604.06377v4, p. 31, Lemma 14; proof pp. 31–32, (17)–(19); late-window variant with E_1 replaced by E_1' (window ((K-1)w(t), t])

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1
import Definitions.hex_4a.hex_25.Def_QueueBandit_QUCB_E1late

namespace QueueBandit.QUCB

theorem lemma_14L {U K : ℕ} (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K)
    (A : QUCBRule U K) (β : ℝ) (hβ : 1 < β) (u : Fin U) (v : ℕ → ℕ) (t : ℕ)
    (hw : 2 / I.eps u ≤ w β t / Real.log t) (hv : (v t : ℝ) + I.vPrime β u t ≤ (t : ℝ) / 2) :
    I.P.real ({ω | I.vPrime β u t < (A.B I u (t - v t) ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t) ≤
      2 / (t : ℝ) ^ 3 := by sorry

end QueueBandit.QUCB
