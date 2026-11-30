-- Prove2me | Theorems.hex_6c.hex_d8.Thm_FoundationsML_MultiClass_svmstruct_slack_rescaling_squared_lagrangian_dual
-- name    : FoundationsML.MultiClass.svmstruct_slack_rescaling_squared_lagrangian_dual
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:14.507135+00:00
-- url     : https://prove2.me/theorems/6cd82959-798e-56f9-94b6-577f998fd528
-- title:
--   Lagrangian dual of $\mathrm{SVM}^{\triangle s}_2$: kernel $J+\delta_{ij}\,n/(C\sqrt{\triangle}\sqrt{\triangle})$, $w^*=\sum\alpha\,\delta\Psi$ (Tsochantaridis et al., Props. 4, 6, 8)
-- statement:
--   This is the Lagrangian duality behind Proposition 8 of Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005): the dual of the slack-rescaled, squared-slack structural SVM $\mathrm{SVM}^{\triangle s}_2$ is the hard-margin dual of Proposition 4 with a modified kernel.
--
--   Fix $n\ge1$ training instances and $C>0$. Constraints are indexed by a finite set $I$ of pairs $r=(i,y)$. Each index has an instance $i(r)$, a difference vector $v_r=\delta\Psi_i(y)$ in a real inner-product space, and a loss value $\triangle_r=\triangle(y_i,y)>0$. The primal problem is
--   $$
--   \min_{w,\xi}\ \frac12\|w\|^2+\frac C{2n}\sum_{i=1}^n\xi_i^2\qquad\text{s.t.}\qquad\langle w,v_r\rangle\ge1-\frac{\xi_{i(r)}}{\sqrt{\triangle_r}}\quad(r\in I).
--   $$
--   For multipliers $\alpha\in\mathbb R^I$ the Lagrangian is
--   $$
--   L(w,\xi;\alpha)=\frac12\|w\|^2+\frac C{2n}\sum_i\xi_i^2-\sum_r\alpha_r\Bigl(\langle w,v_r\rangle-1+\frac{\xi_{i(r)}}{\sqrt{\triangle_r}}\Bigr).
--   $$
--   Let $\Theta(\alpha)=\sum_r\alpha_r-\frac12\sum_{r,q}\alpha_r\alpha_qJ_{rq}$, with the modified kernel
--   $$
--   J_{rq}=\langle v_r,v_q\rangle+\mathbb 1\{i(r)=i(q)\}\frac{n}{C\sqrt{\triangle_r}\sqrt{\triangle_q}} .
--   $$
--   Then:
--   1. $\Theta(\alpha)\le L(w,\xi;\alpha)$ for all $w,\xi$;
--   2. equality holds at $w^*=\sum_r\alpha_rv_r$ and $\xi^*_i=\sum_{r:\,i(r)=i}\dfrac{n\,\alpha_r}{C\sqrt{\triangle_r}}$, so $\Theta$ is the Lagrangian dual function;
--   3. (weak duality) if $\alpha\ge0$ and $(w,\xi)$ is primal feasible, then $\Theta(\alpha)$ is at most the primal objective at $(w,\xi)$.
--
--   The formulas for $w^*$ and $\xi^*$ are the primal–dual relations used in the proof of Proposition 14, the cutting-plane step bound for $\mathrm{SVM}^{\triangle s}_2$. Taking $\triangle\equiv1$ gives Proposition 6, the dual of $\mathrm{SVM}_2$.
--
--   **Formalization Note** The multi-index $(i,y)$ is abstracted to an index type with an instance map `own`. The slack variables are unconstrained, as in the source's $\mathrm{SVM}_2$ formulations.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 3.1, Propositions 4, 6 and 8, pp. 1460-1461 (primal SVM^{Δs}_2, Section 2.2.3; primal-dual relations as in the proof of Proposition 14, p. 1467)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem svmstruct_slack_rescaling_squared_lagrangian_dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (hΔ : ∀ r, 0 < Δ r) (α : I → ℝ) :
    let K : I → I → ℝ := fun r q =>
      inner ℝ (v r) (v q) + if own r = own q then (n : ℝ) / (C * (√(Δ r) * √(Δ q))) else 0
    let Θ : ℝ := ∑ r, α r - 1 / 2 * ∑ r, ∑ q, α r * α q * K r q
    let L : E → (Fin n → ℝ) → ℝ := fun w ξ => 1 / 2 * ‖w‖ ^ 2 + C / (2 * n) * ∑ i, ξ i ^ 2 -
      ∑ r, α r * (inner ℝ w (v r) - 1 + ξ (own r) / √(Δ r))
    let wstar : E := ∑ r, α r • v r
    let ξstar : Fin n → ℝ := fun i => ∑ r, if own r = i then (n : ℝ) * α r / (C * √(Δ r)) else 0
    (∀ (w : E) (ξ : Fin n → ℝ), Θ ≤ L w ξ) ∧ L wstar ξstar = Θ ∧
    (∀ (w : E) (ξ : Fin n → ℝ), (∀ r, 1 - ξ (own r) / √(Δ r) ≤ inner ℝ w (v r)) → (∀ r, 0 ≤ α r) →
      Θ ≤ 1 / 2 * ‖w‖ ^ 2 + C / (2 * n) * ∑ i, ξ i ^ 2) := by sorry

end FoundationsML.MultiClass
