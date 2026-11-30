-- Prove2me | Theorems.hex_c5.hex_0e.Thm_FoundationsML_MultiClass_svmstruct_slack_rescaling_scale_invariance
-- name    : FoundationsML.MultiClass.svmstruct_slack_rescaling_scale_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:27:00.168198+00:00
-- url     : https://prove2.me/theorems/c50e8cfe-6887-5402-99d2-a67d3d5693e5
-- title:
--   Slack rescaling is scale invariant: $\mathrm{SVM}^{\triangle s}_1(C)$ and $\mathrm{SVM}^{\eta\triangle s}_1(C/\eta)$ share optimal $w$ (Tsochantaridis et al., Prop. 3)
-- statement:
--   This is Proposition 3 of Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005), the scale invariance of the slack-rescaling formulation $\mathrm{SVM}^{\triangle s}_1$.
--
--   Consider $n$ training instances, with constraints indexed by pairs $r=(i,y)$. Each index has an instance $i(r)$, a difference vector $v_r=\delta\Psi_i(y)$ in a real inner-product space, and a loss value $L_r=\triangle(y_i,y)>0$. For a loss $L$ and a regularization constant $c$, the problem $\mathrm{SVM}^{L s}_1(c)$ minimizes
--   $$
--   \mathrm{Obj}_c(w,\xi)=\frac12\|w\|^2+\frac cn\sum_{i=1}^n\xi_i
--   $$
--   subject to $\xi\ge0$ and $\langle w,v_r\rangle\ge1-\xi_{i(r)}/L_r$ for every $r$. Let $\eta>0$ and $\triangle'=\eta\triangle$. Then:
--
--   1. $(w,\xi)$ is feasible for $\mathrm{SVM}^{\triangle s}_1$ if and only if $(w,\eta\xi)$ is feasible for $\mathrm{SVM}^{\triangle' s}_1$;
--   2. $\mathrm{Obj}_{C/\eta}(w,\eta\xi)=\mathrm{Obj}_C(w,\xi)$;
--   3. consequently, a weight vector $w$ is part of an optimal solution of $\mathrm{SVM}^{\triangle s}_1(C)$ if and only if it is part of an optimal solution of $\mathrm{SVM}^{\triangle' s}_1(C')$ with $C'=C/\eta$.
--
--   So rescaling the loss can be compensated by rescaling $C$, and the optimal weight vector is unchanged. This is an advantage of slack rescaling over margin rescaling, which is not scale invariant.
--
--   **Formalization Note** "Part of an optimal solution" means: there is a slack vector $\xi$ such that $(w,\xi)$ is feasible and minimizes the objective over all feasible pairs. The constraint index set is an arbitrary type with an instance map `own`.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 2.2.5, Proposition 3, p. 1459 (problem SVM^{Δs}_1, Section 2.2.3, p. 1458)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem svmstruct_slack_rescaling_scale_invariance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} (n : ℕ) (own : I → Fin n) (v : I → E) (Δ : I → ℝ) (hΔ : ∀ r, 0 < Δ r)
    (C η : ℝ) (hη : 0 < η) :
    let Feas : (I → ℝ) → E → (Fin n → ℝ) → Prop := fun L w ξ =>
      (∀ i, 0 ≤ ξ i) ∧ ∀ r, 1 - ξ (own r) / L r ≤ inner ℝ w (v r)
    let Obj : ℝ → E → (Fin n → ℝ) → ℝ := fun c w ξ => 1 / 2 * ‖w‖ ^ 2 + c / n * ∑ i, ξ i
    (∀ w ξ, Feas Δ w ξ ↔ Feas (fun r => η * Δ r) w (fun i => η * ξ i)) ∧
    (∀ w ξ, Obj (C / η) w (fun i => η * ξ i) = Obj C w ξ) ∧
    (∀ w, (∃ ξ, Feas Δ w ξ ∧ ∀ w' ξ', Feas Δ w' ξ' → Obj C w ξ ≤ Obj C w' ξ') ↔
      (∃ ξ, Feas (fun r => η * Δ r) w ξ ∧
        ∀ w' ξ', Feas (fun r => η * Δ r) w' ξ' → Obj (C / η) w ξ ≤ Obj (C / η) w' ξ')) := by sorry

end FoundationsML.MultiClass
