-- Prove2me | Theorems.hex_7b.hex_3a.Thm_FoundationsML_MultiClass_isc_condition_invariant_under_cost_rescaling
-- name    : FoundationsML.MultiClass.isc_condition_invariant_under_cost_rescaling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:43:54.252939+00:00
-- url     : https://prove2.me/theorems/7b3a3b72-05ed-55c6-8372-030a7a4a3e73
-- title:
--   ISC transfers across cost-weighted losses by rescaling $\Psi_c\mapsto\Psi_c a''_c/a'_c$ (Zhang, Prop 4)
-- statement:
--   This is Proposition 4 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4). It says that an infinite-sample-consistent surrogate for one cost-weighted classification loss yields one for any other cost weighting, after rescaling each class's surrogate.
--
--   **Setting.** Let $\Psi_1,\dots,\Psi_K:\mathbb R^K\to\mathbb R$ be the per-class surrogate losses and $\Omega\subseteq\mathbb R^K$ a constraint set. For a probability vector $q\in\Lambda_K$ ($q_c\ge0$, $\sum_cq_c=1$), the conditional surrogate risk is $W(q,f)=\sum_kq_k\Psi_k(f)$. For positive class costs $a_1,\dots,a_K$ (the loss (3) charges $a_c$ for misclassifying an example of class $c$), the second ISC condition reads:
--   $$
--   \inf_{f\in\Omega}W(q,f)\ <\ \inf\Big\{W(q,f):\ f\in\Omega,\ f_c=\max_kf_k\Big\}
--   $$
--   for every $q\in\Lambda_K$ and every label $c$ that is not cost-optimal, i.e. such that $a_cq_c<a_kq_k$ for some $k$.
--
--   **Statement.** Let $a',a''\in(0,\infty)^K$. If $[\Psi_c]$ satisfies the ISC condition with respect to the costs $a'$, then the rescaled surrogates $[\Psi_c\,a''_c/a'_c]$ satisfy the ISC condition with respect to the costs $a''$.
--
--   ISC is the property that, for every distribution, minimizing the surrogate risk drives the cost-weighted classification risk to its Bayes value (Zhang's Theorem 3). By this proposition, it suffices to study the 0-1 loss ($a_c\equiv1$), which is the reduction Zhang makes for the rest of Section 4. The first ISC condition, continuity, is unaffected by positive rescaling.
--
--   **Formalization Note.** Infima are `sInf` of the image sets in $\mathbb R$. The condition $f_c=\sup_kf_k$ is written $\forall k,\ f_k\le f_c$. Zhang's proof applies the hypothesis to the unnormalized vector $q'_c=q_ca''_c/a'_c$. The formal proof normalizes it first; this changes nothing, because both sides of the ISC inequality scale linearly in $q$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4, Proposition 4 (with Definition of ISC, Eq. (3) cost-weighted loss)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem isc_condition_invariant_under_cost_rescaling {K : ℕ} (Ψ : Fin K → (Fin K → ℝ) → ℝ) (Ω : Set (Fin K → ℝ))
    (a' a'' : Fin K → ℝ) (ha' : ∀ c, 0 < a' c) (ha'' : ∀ c, 0 < a'' c)
    (hISC : ∀ q : Fin K → ℝ, (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → ∀ c, (∃ k, a' c * q c < a' k * q k) →
      sInf ((fun f => ∑ k, q k * Ψ k f) '' Ω) <
        sInf ((fun f => ∑ k, q k * Ψ k f) '' {f | f ∈ Ω ∧ ∀ k, f k ≤ f c})) :
    ∀ q : Fin K → ℝ, (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → ∀ c, (∃ k, a'' c * q c < a'' k * q k) →
      sInf ((fun f => ∑ k, q k * (Ψ k f * a'' k / a' k)) '' Ω) <
        sInf ((fun f => ∑ k, q k * (Ψ k f * a'' k / a' k)) '' {f | f ∈ Ω ∧ ∀ k, f k ≤ f c}) := by sorry

end FoundationsML.MultiClass
