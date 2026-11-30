-- Prove2me | Theorems.hex_83.hex_6e.Thm_FoundationsRL_E2DStructured_ereal_sum_bound
-- name    : FoundationsRL.E2DStructured.ereal_sum_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:21:28.598052+00:00
-- url     : https://prove2.me/theorems/836e6fef-c216-47c1-bfe5-3f8a7119aaab
-- title:
--   Summing per-round DEC inequalities in the extended reals
-- statement:
--   Let $T\in\mathbb N$, $\gamma\ge0$, $\mathrm{est}\in\mathbb R$, let $g_t,s_t\in[0,\infty]$ and $d_t\in[-\infty,\infty]$ for $t=0,\dots,T-1$. Suppose that for every round $t<T$
--   $$g_t-\gamma\,s_t\le d_t$$
--   in the extended reals, and that $\sum_{t<T}s_t\le\mathrm{est}$. Then
--   $$\sum_{t=0}^{T-1}g_t\;\le\;\sum_{t=0}^{T-1}d_t+\gamma\cdot\mathrm{est}.$$
--
--   This is the summation step of the proof of Proposition 13 (p. 66) and of Propositions 19 and 23: $g_t$ is the per-round regret $\mathbb E_{\pi\sim p^t}[f^\star(\pi_{f^\star})-f^\star(\pi)]$, $s_t$ is the per-round squared estimation error, and $d_t$ is the DEC value that the E2D choice certifies at round $t$. Summing the per-round inequalities and bounding the cumulative estimation error by $\mathrm{EstSq}$ gives the regret bound.
--
--   **Formalization Note.** $g_t$ and $s_t$ are elements of `ℝ≥0∞` coerced to `EReal`; the hypothesis on the cumulative error forces every $s_t$ to be finite, so no $\infty-\infty$ arises.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §4.2, proof of Proposition 13, p. 66 (summing across rounds)

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace FoundationsRL.E2DStructured

theorem ereal_sum_bound (T : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) (g s : ℕ → ℝ≥0∞) (d : ℕ → EReal) (est : ℝ)
    (hround : ∀ t < T, (g t : EReal) - (γ : EReal) * (s t : EReal) ≤ d t)
    (hest : ((∑ t ∈ Finset.range T, s t : ℝ≥0∞) : EReal) ≤ (est : EReal)) :
    ((∑ t ∈ Finset.range T, g t : ℝ≥0∞) : EReal) ≤
      ∑ t ∈ Finset.range T, d t + (γ : EReal) * (est : EReal) := by sorry

end FoundationsRL.E2DStructured
