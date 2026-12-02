-- Prove2me | Theorems.hex_71.hex_3e.Thm_QueueBandit_QUCB_lemma_13L
-- name    : QueueBandit.QUCB.lemma_13L
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:10:24.274693+00:00
-- url     : https://prove2.me/theorems/713e5f1a-9480-50cf-afda-18e13294caa6
-- title:
--   Lemma 13 (late window), p. 30 — P[{Q_u(l) > 2K w(t)} ∩ ℰ₁' ∩ ℰ₂] ≤ 1/t³ for every l ∈ [1, t] when w(t)/log t ≥ 2/ε_u
-- statement:
--   Throughout, $(\lambda,\mu)$ is an instance of the $U\times K$ switch satisfying Assumptions 1 and 2 (entries in $[0,1]$, unique optimal matching $k^*$, $\epsilon_u=\mu^*_u-\lambda_u>0$), $2\le K$ and $U\le K$, and $\mathbb P$ is the law of the system started from the stationary law $\pi_{(\lambda,\mu^*)}$ of Assumption 3. Run Q-UCB with any covering family and tie-breaking rules, fix $\beta>1$, $w(t)=t^{1-1/\beta}$, and let $\mathcal E_1'$ be as in Lemma 11 and $\mathcal E_2=\{\sum_{l=1}^t\mathsf E(l)\le Kw(t)\}$. Then for every $t$ with $w(t)/\log t\ge 2/\epsilon_u$ and every $l\in[1,t]$,
--   $$\mathbb P\big[\{Q_u(l)>2Kw(t)\}\cap\mathcal E_1'\cap\mathcal E_2\big]\ \le\ \frac1{t^3}.$$
--
--   This coarse bound on the queue length is the starting point of the recursive refinement of Lemmas 14, 16 and 17.
--
--   **Formalization Note** The proof uses that $Q^*_u(l)$ has the stationary law (Assumption 3), which is the geometric law of the `Model` module.
--
--   **Late-window variant.** This is Lemma 13 of the source with $\mathcal E_1$ replaced by the late-window event $\mathcal E_1'=\{\sum_{l=\lfloor(K-1)w(t)\rfloor+1}^{t}\sum_u\sum_{k\ne k^*_u}I_{uk}(l)=0\}$ (definition `QueueBandit_QUCB_E1late`). Under the stated hypotheses every window used in the proof starts after $(K-1)w(t)$, so the source argument applies unchanged. The variant is needed because the original event $\mathcal E_1$ of Lemma 11 need not be likely when $K$ is large.
-- source:
--   Krishnasamy, Sen, Johari and Shakkottai, arXiv:1604.06377v4, p. 30, Lemma 13; proof pp. 30–31; late-window variant with E_1 replaced by E_1' (window ((K-1)w(t), t])

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1
import Definitions.hex_4a.hex_25.Def_QueueBandit_QUCB_E1late

namespace QueueBandit.QUCB

theorem lemma_13L {U K : ℕ} (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K)
    (A : QUCBRule U K) (β : ℝ) (hβ : 1 < β) (u : Fin U) (t l : ℕ) (hl₁ : 1 ≤ l) (hlt : l ≤ t)
    (hw : 2 / I.eps u ≤ w β t / Real.log t) :
    I.P.real ({ω | 2 * (K : ℝ) * w β t < (A.Q I u l ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t) ≤
      1 / (t : ℝ) ^ 3 := by sorry

end QueueBandit.QUCB
