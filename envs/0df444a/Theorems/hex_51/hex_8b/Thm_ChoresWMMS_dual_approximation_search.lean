-- Prove2me | Theorems.hex_51.hex_8b.Thm_ChoresWMMS_dual_approximation_search
-- name    : ChoresWMMS.dual_approximation_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:40:45.712531+00:00
-- url     : https://prove2.me/theorems/518b3576-55fd-541b-a52d-ccf4f81bed50
-- title:
--   Dual-approximation search: first accepted guess gives $W\le(1+\epsilon)g_k\le(1+\epsilon)(1+\delta)W$
-- statement:
--   The search part of the Hochbaum–Shmoys dual-approximation scheme, in abstract form.
--
--   Let $W$ be an unknown optimum (for instance the minimum makespan, i.e. $\mathrm{WMMS}_i/w_i$), known to satisfy $0\le L\le W\le nL$. Let $\delta>0$ and $\epsilon\ge0$, and consider the guesses $g_k=L(1+\delta)^k$. Let $\mathrm{acc}(k)$ be the answer of a relaxed decision procedure on guess $g_k$, with two properties:
--
--   1. (completeness) if $W\le g_k$ then $\mathrm{acc}(k)$ holds;
--   2. (soundness) if $\mathrm{acc}(k)$ holds then $W\le(1+\epsilon)g_k$ (the procedure exhibits a solution of value at most $(1+\epsilon)g_k$).
--
--   Then the first accepted index $k$ satisfies $k\le\lceil (n-1)/\delta\rceil$, and
--   $$
--   W\ \le\ (1+\epsilon)\,g_k\ \le\ (1+\epsilon)(1+\delta)\,W .
--   $$
--
--   In Hochbaum–Shmoys, the relaxed decision procedure is the $\epsilon$-dual approximation for bin packing with variable bin sizes. This lemma shows that scanning polynomially many guesses turns it into a $(1+\epsilon)(1+\delta)$-approximation of the optimum. That is how Appendix A.2 obtains a $(1+\epsilon)$-approximation of $\mathrm{WMMS}_i$, starting from the bracket in [wmms_search_interval](p2m:theorem/fde2a6d0-f44a-5ab9-b0fa-f8885770d543).
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): PTAS of [21] for WMMS_i; [21] Hochbaum & Shmoys, 'A polynomial approximation scheme for scheduling on uniform processors: using the dual approximation approach', SIAM J. Comput. 17(3):539-551, 1988.

import Mathlib

namespace ChoresWMMS

theorem dual_approximation_search (n : ℕ) (L W δ ε : ℝ) (hL : 0 ≤ L) (hLW : L ≤ W) (hWn : W ≤ n * L)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (acc : ℕ → Prop) [DecidablePred acc]
    (hcomplete : ∀ k, W ≤ L * (1 + δ) ^ k → acc k)
    (hsound : ∀ k, acc k → W ≤ (1 + ε) * (L * (1 + δ) ^ k)) :
    ∃ k : ℕ, k ≤ ⌈((n : ℝ) - 1) / δ⌉₊ ∧ acc k ∧ (∀ k' < k, ¬ acc k') ∧
      W ≤ (1 + ε) * (L * (1 + δ) ^ k) ∧
      (1 + ε) * (L * (1 + δ) ^ k) ≤ (1 + ε) * (1 + δ) * W := by sorry

end ChoresWMMS
