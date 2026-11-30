-- Prove2me | Theorems.hex_b8.hex_22.Thm_FoundationsML_MultiClass_svmstruct_slack_rescaling_iteration_bound
-- name    : FoundationsML.MultiClass.svmstruct_slack_rescaling_iteration_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:17:49.031514+00:00
-- url     : https://prove2.me/theorems/b822a1ca-e9d6-5be0-9582-ce27395f9e73
-- title:
--   $\mathrm{SVM}^{\triangle s}_1$ cutting plane adds at most $\max\{2n\bar\triangle/\varepsilon,\ 8C\bar\triangle^3\bar R^2/\varepsilon^2\}$ constraints (Tsochantaridis et al., Thm. 18)
-- statement:
--   This is Theorem 18 of Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005) for the slack-rescaled, linear-slack structural SVM $\mathrm{SVM}^{\triangle s}_1$, together with the two facts its proof uses: weak duality, and the bound $C\bar\triangle$ on the dual value.
--
--   Fix $n\ge1$ training instances and $C>0$. Dual variables $\alpha_r$ are indexed by a finite set $I$ of pairs $r=(i,y)$. Each index carries its instance $i(r)$, a difference vector $v_r=\delta\Psi_i(y)$ in a real inner-product space, and a loss value $\triangle_r=\triangle(y_i,y)>0$. The dual objective and dual feasible set are
--   $$
--   \Theta(\alpha)=\sum_r\alpha_r-\frac12\Bigl\|\sum_r\alpha_rv_r\Bigr\|^2,\qquad \alpha\ge0,\quad \sum_{r:\,i(r)=i}\frac{\alpha_r}{\triangle_r}\le\frac Cn\ \ (i=1,\dots,n).
--   $$
--   The primal problem minimizes $\frac12\|w\|^2+\frac Cn\sum_i\xi_i$ subject to $\xi\ge0$ and $\langle w,v_r\rangle\ge1-\xi_{i(r)}/\triangle_r$ for all $r$. Then:
--
--   1. (weak duality) for every dual-feasible $\alpha$ and every primal-feasible $(w,\xi)$, $\Theta(\alpha)\le\frac12\|w\|^2+\frac Cn\sum_i\xi_i$;
--   2. if $0<\bar\triangle$ and $\triangle_r\le\bar\triangle$ for all $r$, then $\Theta(\alpha)\le C\bar\triangle$ for every dual-feasible $\alpha$;
--   3. (iteration bound) let $\bar\triangle$ be as in item 2 and let $\bar R,\varepsilon>0$. Let $\alpha^{(0)},\dots,\alpha^{(t)}$ be dual-feasible with $\Theta(\alpha^{(0)})\ge0$, where each step raises the dual by at least the amount guaranteed by Proposition 16:
--   $$
--   \Theta(\alpha^{(k+1)})\ \ge\ \Theta(\alpha^{(k)})+\min\Bigl\{\frac{C\varepsilon}{2n},\ \frac{\varepsilon^2}{8\bar\triangle^2\bar R^2}\Bigr\}.
--   $$
--   Then
--   $$
--   t\ \le\ \max\Bigl\{\frac{2n\bar\triangle}{\varepsilon},\ \frac{8C\bar\triangle^3\bar R^2}{\varepsilon^2}\Bigr\}.
--   $$
--
--   Item 3 is the statement that Algorithm 1 adds at most this many constraints to the working set. The bound does not depend on $|\mathcal Y|$, which may be exponential or infinite.
--
--   **Formalization Note** The multi-index $(i,y)$ is abstracted to an index type with an instance map `own`. The algorithm's run is modeled by the sequence of dual iterates; the per-step increase is the hypothesis supplied by Proposition 16.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 3.3, Theorem 18 (SVM^{Δs}_1 case) and its proof, p. 1469; dual from Propositions 4 and 7, p. 1462

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem svmstruct_slack_rescaling_iteration_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (hΔ : ∀ r, 0 < Δ r) :
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, a r - 1 / 2 * ‖∑ r, a r • v r‖ ^ 2
    let DualFeas : (I → ℝ) → Prop := fun a => (∀ r, 0 ≤ a r) ∧
      ∀ i, ∑ r ∈ univ.filter (fun r => own r = i), a r / Δ r ≤ C / n
    -- (a) weak duality
    (∀ a, DualFeas a → ∀ (w : E) (ξ : Fin n → ℝ), (∀ i, 0 ≤ ξ i) →
      (∀ r, 1 - ξ (own r) / Δ r ≤ inner ℝ w (v r)) →
      Θ a ≤ 1 / 2 * ‖w‖ ^ 2 + C / n * ∑ i, ξ i) ∧
    -- (b) the dual value is at most C Δ̄
    (∀ Δbar : ℝ, 0 < Δbar → (∀ r, Δ r ≤ Δbar) → ∀ a, DualFeas a → Θ a ≤ C * Δbar) ∧
    -- (c) the iteration bound of Theorem 18 for SVM^{Δs}_1
    (∀ (Δbar Rbar ε : ℝ), 0 < Δbar → (∀ r, Δ r ≤ Δbar) → 0 < Rbar → 0 < ε →
      ∀ (t : ℕ) (α : ℕ → I → ℝ), (∀ k ≤ t, DualFeas (α k)) → 0 ≤ Θ (α 0) →
      (∀ k < t, Θ (α k) + min (C * ε / (2 * n)) (ε ^ 2 / (8 * Δbar ^ 2 * Rbar ^ 2)) ≤
        Θ (α (k + 1))) →
      (t : ℝ) ≤ max (2 * n * Δbar / ε) (8 * C * Δbar ^ 3 * Rbar ^ 2 / ε ^ 2)) := by sorry

end FoundationsML.MultiClass
