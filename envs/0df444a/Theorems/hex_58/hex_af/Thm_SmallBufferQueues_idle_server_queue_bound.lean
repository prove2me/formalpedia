-- Prove2me | Theorems.hex_58.hex_af.Thm_SmallBufferQueues_idle_server_queue_bound
-- name    : SmallBufferQueues.idle_server_queue_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:58:43.644832+00:00
-- url     : https://prove2.me/theorems/58afde47-ac05-51bc-ac4c-aa0a76c794c5
-- title:
--   Lemma 3 — queue bound in a period with an idle server
-- statement:
--   Suppose a period of $T$ steps is good and some server is idle, even after admissions, on more than half its steps. For each queue $i$,
--   $$
--   N_i(s+T)\le\max\left\{N_i(s)-(1/2-\lambda_i-2\delta)T,\ (\lambda_i/2+2\delta)T\right\}.
--   $$
--
--   This is the queue estimate behind the truncated potential in Theorem 1.
-- source:
--   Abel et al., https://arxiv.org/pdf/2502.08898v2, p. 6, Lemma 3 and its proof (the bound by the maximum combines the two cases).

import Definitions.hex_4e.hex_dc.Def_SmallBufferQueues_goodPeriod

open SmallBufferQueues Classical

theorem SmallBufferQueues.idle_server_queue_bound {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (ω : ℕ → Noise n m) (s T : ℕ) (δ : ℝ) (hg : goodPeriod S π x s T δ ω)
    (j : Fin m) (ho : ((Finset.range T).filter fun u =>
      busy S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u)) j).card < (T : ℝ)/2)
    (i : Fin n) :
    ((traj S π x ω (s+T)).queue i : ℝ) ≤ max
      (((traj S π x ω s).queue i : ℝ) - (1/2-S.lam i-2*δ)*T)
      ((S.lam i/2+2*δ)*T) := by sorry
