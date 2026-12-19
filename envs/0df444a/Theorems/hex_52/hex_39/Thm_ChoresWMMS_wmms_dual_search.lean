-- Prove2me | Theorems.hex_52.hex_39.Thm_ChoresWMMS_wmms_dual_search
-- name    : ChoresWMMS.wmms_dual_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:43:56.764011+00:00
-- url     : https://prove2.me/theorems/5239632b-0108-5ac7-a5fb-47eb1611e261
-- title:
--   Relaxed WMMS test on $\lceil (n-1)/\delta\rceil+1$ guesses gives $\mathrm{WMMS}_i\le\mu\le(1+\epsilon)(1+\delta)\mathrm{WMMS}_i$
-- statement:
--   Polynomially many calls to a relaxed WMMS test give a $(1+\epsilon)(1+\delta)$-approximation of $\mathrm{WMMS}_i$.
--
--   Let $I$ be a valid instance with $n$ agents, let $i$ be an agent, $\delta>0$, $\epsilon\ge0$. Put
--   $$
--   L=\frac{w_i\,v_i(M)}{\sum_l w_l},\qquad g_k=L(1+\delta)^k\quad(k=0,1,2,\dots).
--   $$
--   Suppose $\mathrm{acc}(k)$ is a test with
--
--   1. (completeness) $\mathrm{WMMS}_i\le g_k\Rightarrow\mathrm{acc}(k)$;
--   2. (soundness) $\mathrm{acc}(k)\Rightarrow\mathrm{WMMS}_i\le(1+\epsilon)g_k$.
--
--   Then the least accepted index $k$ satisfies $k\le\lceil (n-1)/\delta\rceil$, and $\mu=(1+\epsilon)g_k$ satisfies
--   $$
--   \mathrm{WMMS}_i\ \le\ \mu\ \le\ (1+\epsilon)(1+\delta)\,\mathrm{WMMS}_i .
--   $$
--
--   This is the WMMS form of the Hochbaum–Shmoys dual-approximation search that Appendix A.2 uses to approximate $\mathrm{WMMS}_i$. It reduces the PTAS for $\mathrm{WMMS}_i$ to a relaxed decision procedure, called on at most $\lceil(n-1)/\delta\rceil+1$ guesses. It combines [the factor-$n$ bracket](p2m:theorem/fde2a6d0-f44a-5ab9-b0fa-f8885770d543) with [the abstract search](p2m:theorem/518b3576-55fd-541b-a52d-ccf4f81bed50).
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): (1+eps)-approximation of WMMS_i via the PTAS of [21] Hochbaum & Shmoys (dual approximation approach), SIAM J. Comput. 17(3):539-551, 1988.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_dual_search {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (acc : ℕ → Prop) [DecidablePred acc]
    (hcomplete : ∀ k, WMMS I i ≤ (I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k → acc k)
    (hsound : ∀ k, acc k →
      WMMS I i ≤ (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k)) :
    ∃ k : ℕ, k ≤ ⌈((Fintype.card N : ℝ) - 1) / δ⌉₊ ∧ acc k ∧ (∀ k' < k, ¬ acc k') ∧
      WMMS I i ≤ (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k) ∧
      (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k) ≤
        (1 + ε) * (1 + δ) * WMMS I i := by sorry

end ChoresWMMS
