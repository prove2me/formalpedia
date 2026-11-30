-- Prove2me | Theorems.hex_5c.hex_fb.Thm_MetricTSPSublinear_discretization_loss
-- name    : MetricTSPSublinear.discretization_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:53:45.260226+00:00
-- url     : https://prove2.me/theorems/5cfb435c-5221-548c-82fe-035d368062cf
-- title:
--   Section 8.2: $D_U=M-w(U)\le M-w(T^*)+n\sigma$
-- statement:
--   The discretization estimate in Section 8.2 of Azarmehr–Behnezhad: "Let $U$ be obtained by rounding its weight on each original MST edge down to an integer multiple of $\sigma$. Let $D_U$ denote the total decrease from the original MST weight to $w(U)$, so
--   $$D_U=M-w(U)\le M-w(T^*)+n\sigma."$$
--
--   **Setting.**
--
--   1. $E$ is the finite edge set of the MST $T$, with at most $n$ edges.
--   2. $w_T(e)$ is the MST weight of $e$, so $M=\sum_{e\in E}w_T(e)$.
--   3. $w^*(e)$ is the weight of $e$ in the aligned tree $T^*$, so $w(T^*)=\sum_{e\in E}w^*(e)$.
--   4. $\sigma>0$ is the discretization step, and $U$ has weights $w_U(e)=\sigma\lfloor w^*(e)/\sigma\rfloor$.
--
--   **Claim.**
--
--   1. For every edge, $w^*(e)-\sigma<w_U(e)\le w^*(e)$.
--   2. The total decrease satisfies
--   $$M-\sum_{e\in E}w_U(e)\ \le\ M-\sum_{e\in E}w^*(e)+n\sigma .$$
--
--   Item 1 is used in Claim 8.13 (heights in $U$ are bounded by heights in $T^*$). Item 2 is the bound on $D_U$, which enters the loss term $2D_U$ of Claim 8.13.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.2, definition of U and D_U before Claim 8.13 (p.30)

import Mathlib

namespace MetricTSPSublinear

theorem discretization_loss {ι : Type} (E : Finset ι) (wT wstar : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (n : ℕ)
    (hE : E.card ≤ n) :
    (∀ e, σ * (⌊wstar e / σ⌋ : ℝ) ≤ wstar e ∧ wstar e - σ < σ * (⌊wstar e / σ⌋ : ℝ)) ∧
    (∑ e ∈ E, wT e) - ∑ e ∈ E, σ * (⌊wstar e / σ⌋ : ℝ) ≤
      (∑ e ∈ E, wT e) - ∑ e ∈ E, wstar e + n * σ := by sorry

end MetricTSPSublinear
