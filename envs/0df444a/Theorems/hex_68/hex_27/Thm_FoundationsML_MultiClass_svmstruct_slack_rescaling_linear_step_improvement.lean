-- Prove2me | Theorems.hex_68.hex_27.Thm_FoundationsML_MultiClass_svmstruct_slack_rescaling_linear_step_improvement
-- name    : FoundationsML.MultiClass.svmstruct_slack_rescaling_linear_step_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:15:38.68283+00:00
-- url     : https://prove2.me/theorems/6827359d-0849-5290-b63b-84b7a147cd37
-- title:
--   Cutting-plane step for $\mathrm{SVM}^{\triangle s}_1$ raises the dual by $\ge\min\{C\varepsilon/2n,\ \varepsilon^2/(8\triangle_i^2R_i^2)\}$ (Tsochantaridis et al., Prop. 16)
-- statement:
--   This is Proposition 16 of Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005). It gives a lower bound on the increase of the dual objective when the cutting-plane algorithm for the slack-rescaled, linear-slack structural SVM ($\mathrm{SVM}^{\triangle s}_1$) adds a violated constraint (step 10 of Algorithm 1).
--
--   Fix $n\ge1$ training instances and $C>0$. The dual variables $\alpha_r$ are indexed by a finite set $I$ of pairs $r=(i,y)$. Each index carries
--   1. its instance $i(r)\in\{1,\dots,n\}$,
--   2. a difference vector $v_r=\delta\Psi_i(y)$ in a real inner-product space,
--   3. a loss value $\triangle_r=\triangle(y_i,y)>0$.
--
--   The dual problem (Propositions 4 and 7 of the source) maximizes
--   $$
--   \Theta(\alpha)=\sum_r\alpha_r-\frac12\Bigl\|\sum_r\alpha_rv_r\Bigr\|^2
--   $$
--   over the feasible set
--   $$
--   \alpha\ge0,\qquad \sum_{r:\,i(r)=i}\frac{\alpha_r}{\triangle_r}\le\frac Cn\quad(i=1,\dots,n).
--   $$
--   Let $\alpha$ be feasible and put $w=\sum_r\alpha_rv_r$. Let $\hat r$ be an index with $\alpha_{\hat r}=0$ (a constraint not yet in the working set), with instance $i=i(\hat r)$. Let $\xi\ge0$ be a slack value for this instance such that
--   1. every index $r$ of instance $i$ with $\alpha_r>0$ is active: $\triangle_r(1-\langle w,v_r\rangle)=\xi$;
--   2. $\hat r$ violates its constraint by at least $\varepsilon>0$: $\triangle_{\hat r}(1-\langle w,v_{\hat r}\rangle)\ge\xi+\varepsilon$.
--
--   When $\alpha$ is optimal on the current working set and $\xi=\xi^*_i$ is the optimal slack, condition 1 is complementary slackness and condition 2 is the selection rule of step 10. Let $\triangle_{\max}$ and $R$ bound $\triangle_r$ and $\|v_r\|$ over all indices $r$ of instance $i$; in the source these are $\triangle_i=\max_y\triangle(y_i,y)$ and $R_i=\max_y\|\delta\Psi_i(y)\|$.
--
--   Then there is a feasible $\alpha'$ with
--   $$
--   \Theta(\alpha')-\Theta(\alpha)\ \ge\ \min\Bigl\{\frac{C\varepsilon}{2n},\ \frac{\varepsilon^2}{8\triangle_{\max}^2R^2}\Bigr\}.
--   $$
--
--   Together with an upper bound on the dual optimum, this per-step bound gives the polynomial iteration bound of the cutting-plane algorithm (Theorem 18 of the source).
--
--   **Formalization Note** The multi-index $(i,y)$ is abstracted to an index type with an instance map `own`. The working-set optimality of $\alpha$ enters only through conditions 1 and 2. If $R=0$, Lean's convention $x/0=0$ makes the second term of the minimum $0$, and the bound is trivial.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 4.1, Proposition 16 (Cases I and II), pp. 1467-1469 (via Corollary 12, pp. 1465-1466; dual from Propositions 4 and 7)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem svmstruct_slack_rescaling_linear_step_improvement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (hΔ : ∀ r, 0 < Δ r) (α : I → ℝ) (hα0 : ∀ r, 0 ≤ α r)
    (hαC : ∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α r / Δ r ≤ C / n)
    (r₀ : I) (hr₀ : α r₀ = 0) (ξ ε Δmax R : ℝ) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    (hΔmax : ∀ r, own r = own r₀ → Δ r ≤ Δmax) (hR : ∀ r, own r = own r₀ → ‖v r‖ ≤ R)
    (hact : ∀ r, own r = own r₀ → 0 < α r → Δ r * (1 - inner ℝ (∑ q, α q • v q) (v r)) = ξ)
    (hviol : ξ + ε ≤ Δ r₀ * (1 - inner ℝ (∑ q, α q • v q) (v r₀))) :
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, a r - 1 / 2 * ‖∑ r, a r • v r‖ ^ 2
    ∃ α' : I → ℝ, (∀ r, 0 ≤ α' r) ∧
      (∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α' r / Δ r ≤ C / n) ∧
      min (C * ε / (2 * n)) (ε ^ 2 / (8 * Δmax ^ 2 * R ^ 2)) ≤ Θ α' - Θ α := by sorry

end FoundationsML.MultiClass
