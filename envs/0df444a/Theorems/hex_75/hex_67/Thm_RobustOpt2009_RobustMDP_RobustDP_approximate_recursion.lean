-- Prove2me | Theorems.hex_75.hex_67.Thm_RobustOpt2009_RobustMDP_RobustDP_approximate_recursion
-- name    : RobustOpt2009.RobustMDP.RobustDP.approximate_recursion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:15:29.588756+00:00
-- url     : https://prove2.me/theorems/756791c8-6c7d-528f-825f-90652eeb0984
-- title:
--   Approximate robust Bellman recursion: per-step error ε gives value error ≤ (N−t)ε
-- statement:
--   Error bound for an approximately computed robust Bellman recursion: if each backward step of (13.3.1) is carried out up to an error $\varepsilon$, then the computed values differ from the true robust values by at most $\varepsilon$ times the number of remaining stages.
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$, and write $Q_t(i,a;v)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_jp(j)v(j)$. Let $w_t\in\mathbb R^n$ satisfy $w_t=c_N$ for $t\ge N$ and
--
--   $$
--   \Big|w_t(i)-\min_aQ_t(i,a;w_{t+1})\Big|\le\varepsilon\qquad(t<N,\ i).
--   $$
--
--   Then for every stage $t$ and state $i$,
--
--   $$
--   |w_t(i)-v^*_t(i)|\le(N-t)^+\,\varepsilon .
--   $$
--
--   Section 13.3.1 bounds the cost of the robust recursion by $mnN$ subproblems, each maximizing a linear form over a tractable convex set $\mathcal P^a_{ti}$. In practice these subproblems are solved to a finite accuracy. The lemma guarantees that solving each of them to accuracy $\varepsilon$ yields robust values accurate to $N\varepsilon$: errors accumulate at most linearly, because the robust Bellman operator is nonexpansive.
--
--   **Formalization Note.** $(N-t)^+$ is the truncated natural subtraction `N - t` cast to $\mathbb R$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1 recursion (13.3.1), p. 350; Section 13.3.1 'Tractability Issues' (mnN maximizations of linear forms over P^a_{ti}), p. 351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem approximate_recursion {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (w : ℕ → Fin n → ℝ) (ε : ℝ) (hT : ∀ t, N ≤ t → w t = M.terminal)
    (hrec : ∀ (t : ℕ) (h : t < N) (i : Fin n),
      |w t i - ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (w (t + 1))| ≤ ε) :
    ∀ (t : ℕ) (i : Fin n), |w t i - Robust.robustValue M t i| ≤ ((N - t : ℕ) : ℝ) * ε := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
