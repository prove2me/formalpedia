-- Prove2me | Theorems.hex_71.hex_a6.Thm_FoundationsML_MultiClass_svmstruct_margin_rescaling_linear_step_improvement
-- name    : FoundationsML.MultiClass.svmstruct_margin_rescaling_linear_step_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:20:58.122464+00:00
-- url     : https://prove2.me/theorems/71a6e767-84a1-53a4-b6c7-0874f136ae87
-- title:
--   Cutting-plane step for $\mathrm{SVM}^{\triangle m}_1$ raises the dual by $\ge\min\{C\varepsilon/2n,\ \varepsilon^2/8R_i^2\}$ (Tsochantaridis et al., Prop. 17, corrected)
-- statement:
--   This is the corrected form of Proposition 17 of Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005). It gives a lower bound on the increase of the dual objective when the cutting-plane algorithm for the margin-rescaled, linear-slack structural SVM ($\mathrm{SVM}^{\triangle m}_1$) adds a violated constraint (step 10 of Algorithm 1).
--
--   Fix $n\ge1$ training instances and $C>0$. The dual variables $\alpha_r$ are indexed by a finite set $I$ of pairs $r=(i,y)$. Each index carries its instance $i(r)$, a difference vector $v_r=\delta\Psi_i(y)$ in a real inner-product space, and a loss value $\triangle_r=\triangle(y_i,y)$. The dual problem (Proposition 9 of the source) maximizes
--   $$
--   \Theta(\alpha)=\sum_r\triangle_r\alpha_r-\frac12\Bigl\|\sum_r\alpha_rv_r\Bigr\|^2
--   $$
--   over the feasible set
--   $$
--   \alpha\ge0,\qquad \sum_{r:\,i(r)=i}\alpha_r\le\frac Cn\quad(i=1,\dots,n).
--   $$
--   Let $\alpha$ be feasible and put $w=\sum_r\alpha_rv_r$. Let $\hat r$ be an index with $\alpha_{\hat r}=0$ and instance $i=i(\hat r)$. Let $\xi\ge0$ satisfy:
--   1. every index $r$ of instance $i$ with $\alpha_r>0$ is active: $\triangle_r-\langle w,v_r\rangle=\xi$;
--   2. $\hat r$ violates its constraint by at least $\varepsilon>0$: $\triangle_{\hat r}-\langle w,v_{\hat r}\rangle\ge\xi+\varepsilon$.
--
--   Let $R\ge\|v_r\|$ for all indices $r$ of instance $i$; in the source $R_i=\max_y\|\delta\Psi_i(y)\|$. Then some feasible $\alpha'$ satisfies
--   $$
--   \Theta(\alpha')-\Theta(\alpha)\ \ge\ \min\Bigl\{\frac{C\varepsilon}{2n},\ \frac{\varepsilon^2}{8R^2}\Bigr\}.
--   $$
--
--   The source prints only the second term, $\varepsilon^2/(8R^2)$. That version is false when $C$ is small, because no feasible point has dual value above $C\max_r\triangle_r$; it is disproved separately. The minimum stated here is the increment that Theorem 18 of the source actually uses, in its iteration bound $\max\{2n\bar\triangle/\varepsilon,\ 8C\bar\triangle\bar R^2/\varepsilon^2\}$ for $\mathrm{SVM}^{\triangle m}_1$.
--
--   **Formalization Note** The multi-index $(i,y)$ is abstracted to an index type with an instance map `own`. No sign condition on the losses is needed. If $R=0$, Lean's convention $x/0=0$ makes the second term $0$.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 4.1, Proposition 17, p. 1469 (corrected with the C*eps/(2n) term used in Theorem 18, p. 1469; dual from Proposition 9, p. 1462)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem svmstruct_margin_rescaling_linear_step_improvement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (α : I → ℝ) (hα0 : ∀ r, 0 ≤ α r)
    (hαC : ∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α r ≤ C / n)
    (r₀ : I) (hr₀ : α r₀ = 0) (ξ ε R : ℝ) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    (hR : ∀ r, own r = own r₀ → ‖v r‖ ≤ R)
    (hact : ∀ r, own r = own r₀ → 0 < α r → Δ r - inner ℝ (∑ q, α q • v q) (v r) = ξ)
    (hviol : ξ + ε ≤ Δ r₀ - inner ℝ (∑ q, α q • v q) (v r₀)) :
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, Δ r * a r - 1 / 2 * ‖∑ r, a r • v r‖ ^ 2
    ∃ α' : I → ℝ, (∀ r, 0 ≤ α' r) ∧
      (∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α' r ≤ C / n) ∧
      min (C * ε / (2 * n)) (ε ^ 2 / (8 * R ^ 2)) ≤ Θ α' - Θ α := by sorry

end FoundationsML.MultiClass
