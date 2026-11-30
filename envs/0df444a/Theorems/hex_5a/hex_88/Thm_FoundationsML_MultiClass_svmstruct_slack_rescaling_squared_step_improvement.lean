-- Prove2me | Theorems.hex_5a.hex_88.Thm_FoundationsML_MultiClass_svmstruct_slack_rescaling_squared_step_improvement
-- name    : FoundationsML.MultiClass.svmstruct_slack_rescaling_squared_step_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:08:57.449134+00:00
-- url     : https://prove2.me/theorems/5a882574-25be-5de3-9eb9-f80bb9ca545c
-- title:
--   Cutting-plane step for $\mathrm{SVM}^{\triangle s}_2$ raises the dual by $\ge\varepsilon^2/(2(\triangle_iR_i^2+n/C))$ (Tsochantaridis et al., Prop. 14)
-- statement:
--   This is Proposition 14 of Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005). It gives a lower bound on the increase of the dual objective when the cutting-plane algorithm for the slack-rescaled, squared-slack structural SVM ($\mathrm{SVM}^{\triangle s}_2$) adds a violated constraint (step 10 of Algorithm 1).
--
--   Fix $n\ge1$ training instances and $C>0$. The dual variables $\alpha_r$ are indexed by a finite set $I$ of pairs $r=(i,y)$. Each index carries
--   1. the instance $i(r)\in\{1,\dots,n\}$ it belongs to,
--   2. a difference vector $v_r=\delta\Psi_i(y)$ in a real inner-product space,
--   3. a loss value $\triangle_r=\triangle(y_i,y)>0$.
--
--   The dual objective is
--   $$
--   \Theta(\alpha)=\sum_r\alpha_r-\frac12\sum_{r,q}\alpha_r\alpha_qJ_{rq},\qquad J_{rq}=\langle v_r,v_q\rangle+\mathbb 1\{i(r)=i(q)\}\frac{n}{C\sqrt{\triangle_r}\sqrt{\triangle_q}} .
--   $$
--   The associated primal quantities are
--   $$
--   w=\sum_r\alpha_rv_r,\qquad \xi_i=\sum_{r:\,i(r)=i}\frac{n\,\alpha_r}{C\sqrt{\triangle_r}} .
--   $$
--   Suppose an index $\hat r$ violates its rescaled margin constraint by more than $\varepsilon>0$:
--   $$
--   \sqrt{\triangle_{\hat r}}\,\bigl(1-\langle w,v_{\hat r}\rangle\bigr)>\xi_{i(\hat r)}+\varepsilon .
--   $$
--   Let $\triangle_{\max}\ge\triangle_{\hat r}$ and $R\ge\|v_{\hat r}\|$; in the source these are $\triangle_i=\max_y\triangle(y_i,y)$ and $R_i=\max_y\|\delta\Psi_i(y)\|$. Then some step $\beta\ge0$ along the coordinate $\hat r$ increases the dual objective by at least
--   $$
--   \Theta(\alpha+\beta e_{\hat r})-\Theta(\alpha)\ \ge\ \frac{\varepsilon^2}{2\bigl(\triangle_{\max}R^2+\frac nC\bigr)} .
--   $$
--   Re-optimizing over a working set that contains $\hat r$ can only increase the objective further, so the bound also holds for the full step of the algorithm.
--
--   This per-step bound, together with an upper bound on the dual optimum, gives the polynomial bound on the number of cutting-plane iterations (Theorem 18 of the source).
--
--   **Formalization Note** The proposition holds for an arbitrary vector $\alpha$; nonnegativity is not needed. The multi-index $(i,y)$ is abstracted to an index type with an instance map `own`.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 4.1, Proposition 14, pp. 1466-1467 (via Lemma 10 and Corollary 11, p. 1465)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem svmstruct_slack_rescaling_squared_step_improvement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (hΔ : ∀ r, 0 < Δ r) (α : I → ℝ) (r₀ : I) (ε Δmax R : ℝ) (hε : 0 < ε)
    (hΔmax : Δ r₀ ≤ Δmax) (hR : ‖v r₀‖ ≤ R) :
    let K : I → I → ℝ := fun r q =>
      inner ℝ (v r) (v q) + if own r = own q then (n : ℝ) / (C * (√(Δ r) * √(Δ q))) else 0
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, a r - 1 / 2 * ∑ r, ∑ q, a r * a q * K r q
    let w : E := ∑ r, α r • v r
    let ξ : Fin n → ℝ := fun i => ∑ r, if own r = i then (n : ℝ) * α r / (C * √(Δ r)) else 0
    ξ (own r₀) + ε < √(Δ r₀) * (1 - inner ℝ w (v r₀)) →
    ∃ β : ℝ, 0 ≤ β ∧
      ε ^ 2 / (2 * (Δmax * R ^ 2 + n / C)) ≤ Θ (fun q => α q + if q = r₀ then β else 0) - Θ α := by sorry

end FoundationsML.MultiClass
