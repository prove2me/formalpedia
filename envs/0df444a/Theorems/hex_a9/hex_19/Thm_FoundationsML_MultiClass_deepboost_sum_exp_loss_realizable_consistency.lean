-- Prove2me | Theorems.hex_a9.hex_19.Thm_FoundationsML_MultiClass_deepboost_sum_exp_loss_realizable_consistency
-- name    : FoundationsML.MultiClass.deepboost_sum_exp_loss_realizable_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:59:14.579159+00:00
-- url     : https://prove2.me/theorems/a91959e5-b9bd-51e9-9232-eff1154adb56
-- title:
--   Realizable $H$-consistency of the sum-exponential DeepBoost loss $\sum_{y\ne y'}e^{1-(f(x,y')-f(x,y))}$
-- statement:
--   Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014, Section 3.2) state that the surrogate loss associated with their objective $F_{\mathrm{sum}}$ is *realizable $H$-consistent*, in the sense of Long and Servedio (2013), when $\Phi$ is the exponential loss. Their proof is in Appendix C, which is not available. This theorem proves the claim for nonnegative combinations of finitely many base scorers.
--
--   **Setting.**
--
--   - $\mathcal Y$ is a finite label set, and $D$ is a probability distribution on $\mathcal X\times\mathcal Y$.
--   - $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to[0,1]$ are measurable base scorers, valued in $[0,1]$ as in the paper's Theorem 1.
--   - For $\alpha\in\mathbb R^N$, the ensemble is $f_\alpha=\sum_j\alpha_jh_j$, and the multi-class prediction at $x$ is a label maximizing $f_\alpha(x,\cdot)$.
--
--   The surrogate risk of the $F_{\mathrm{sum}}$ loss with $\Phi=\exp$ is
--   $$
--   \mathcal R(\alpha)=\mathbb E_{(x,y')\sim D}\Big[\sum_{y\ne y'}e^{\,1-(f_\alpha(x,y')-f_\alpha(x,y))}\Big].
--   $$
--   The multi-class error, counting ties as errors, is
--   $$
--   \mathrm{err}(\alpha)=\Pr_{(x,y')\sim D}\big[\exists\,y\ne y':\ f_\alpha(x,y')\le f_\alpha(x,y)\big].
--   $$
--
--   **Statement.**
--
--   1. $\mathcal R(\alpha)\ge0$ and $\mathrm{err}(\alpha)\le\mathcal R(\alpha)/e$ for every $\alpha$.
--   2. Suppose the problem is realizable: some $\alpha_0\ge0$ has $\mathrm{err}(\alpha_0)=0$. Then the following hold.
--      - $\inf_{\alpha\ge0}\mathcal R(\alpha)=0$: for every $\varepsilon>0$ there is $\alpha\ge0$ with $\mathcal R(\alpha)<\varepsilon$.
--      - Every surrogate-risk minimizing sequence is error-consistent: if $\mathcal R(\alpha_n)\to0$, then $\mathrm{err}(\alpha_n)\to0$.
--
--   Together these give realizable $H$-consistency. Whenever some ensemble classifies perfectly, driving the $F_{\mathrm{sum}}$ surrogate risk to its infimum drives the multi-class error to zero.
--
--   **Formalization Note.** The inner sum over $y\ne y'$ is written as a sum over all labels with the term $y=y'$ set to $0$. $\mathcal Y$ carries the discrete $\sigma$-algebra.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 3.2: 'we prove that the loss functions associated to F_max and F_sum are realizable H-consistent (see Long and Servedio [2013]) in the common cases where the exponential or logistic losses are used' (proof in Appendix C, not available; here the F_sum loss with Phi = exp, base scorers valued in [0,1] as in Theorem 1, hypotheses f = sum_j alpha_j h_j with alpha >= 0); notion of realizable H-consistency from Long and Servedio, Consistency versus realizable H-consistency for multiclass classification, ICML 2013

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Filter Topology

open Finset in
theorem deepboost_sum_exp_loss_realizable_consistency {X L : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L]
    [MeasurableSpace L] [DiscreteMeasurableSpace L] {N : ℕ}
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : Fin N → X × L → ℝ) (hmeas : ∀ j, Measurable (h j)) (h01 : ∀ j z, 0 ≤ h j z ∧ h j z ≤ 1) :
    let f : (Fin N → ℝ) → X × L → ℝ := fun α z => ∑ j, α j * h j z
    let ℛ : (Fin N → ℝ) → ℝ := fun α => ∫ p, ∑ y : L,
      (if y = p.2 then 0 else Real.exp (1 - (f α p - f α (p.1, y)))) ∂D
    let err : (Fin N → ℝ) → ℝ := fun α => (D {p | ∃ y, y ≠ p.2 ∧ f α p ≤ f α (p.1, y)}).toReal
    (∀ α, 0 ≤ ℛ α) ∧
    (∀ α, err α ≤ ℛ α / Real.exp 1) ∧
    ((∃ α₀ : Fin N → ℝ, (∀ j, 0 ≤ α₀ j) ∧ err α₀ = 0) →
      (∀ ε > 0, ∃ α : Fin N → ℝ, (∀ j, 0 ≤ α j) ∧ ℛ α < ε) ∧
      ∀ αs : ℕ → Fin N → ℝ, Tendsto (fun n => ℛ (αs n)) atTop (𝓝 0) →
        Tendsto (fun n => err (αs n)) atTop (𝓝 0)) := by sorry

end FoundationsML.MultiClass
