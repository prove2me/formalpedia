-- Prove2me | Theorems.hex_5d.hex_f6.Thm_FoundationsML_MultiClass_deepboost_sum_max_losses_realizable_consistency
-- name    : FoundationsML.MultiClass.deepboost_sum_max_losses_realizable_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:01:13.512036+00:00
-- url     : https://prove2.me/theorems/5df66a79-6292-4d0f-ac0f-fde0a5a7a9b9
-- title:
--   Realizable $H$-consistency of the $F_{\mathrm{sum}}$ and $F_{\max}$ DeepBoost losses for exponential, logistic and similar $\Phi$
-- statement:
--   Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014, Section 3.2) state that the losses associated with the objectives $F_{\max}$ and $F_{\mathrm{sum}}$ are realizable $H$-consistent (Long and Servedio, 2013) for the exponential and logistic losses. This theorem proves the claim for both objectives and for a whole class of surrogate functions $\Phi$ that contains both of these losses.
--
--   **Setting.**
--
--   - $\mathcal Y$ is a finite label set with at least two labels, and $D$ is a probability distribution on $\mathcal X\times\mathcal Y$.
--   - $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to[0,1]$ are measurable base scorers, and $f_\alpha=\sum_j\alpha_jh_j$.
--   - $\Phi:\mathbb R\to\mathbb R$ is non-decreasing and nonnegative, satisfies $\Phi(u)\to0$ as $u\to-\infty$, and has $\Phi(1)>0$. Examples are $\Phi(u)=e^u$ and $\Phi(u)=\log(1+e^u)$.
--
--   For $(x,y')$ and $y\ne y'$, write $\Phi_y=\Phi\big(1-(f_\alpha(x,y')-f_\alpha(x,y))\big)$. The two surrogate risks are
--   $$
--   \mathcal R_{\mathrm{sum}}(\alpha)=\mathbb E\Big[\sum_{y\ne y'}\Phi_y\Big],\qquad
--   \mathcal R_{\max}(\alpha)=\mathbb E\Big[\max_{y\ne y'}\Phi_y\Big].
--   $$
--   The multi-class error, counting ties as errors, is $\mathrm{err}(\alpha)=\Pr[\exists\,y\ne y':\ f_\alpha(x,y')\le f_\alpha(x,y)]$.
--
--   **Statement.**
--
--   1. $\mathrm{err}(\alpha)\le\mathcal R_{\mathrm{sum}}(\alpha)/\Phi(1)$ and $\mathrm{err}(\alpha)\le\mathcal R_{\max}(\alpha)/\Phi(1)$ for every $\alpha$.
--   2. Suppose some $\alpha_0\ge0$ has $\mathrm{err}(\alpha_0)=0$. Then, for each of $\mathcal R=\mathcal R_{\mathrm{sum}}$ and $\mathcal R=\mathcal R_{\max}$, the following hold.
--      - $\inf_{\alpha\ge0}\mathcal R(\alpha)=0$.
--      - Every sequence with $\mathcal R(\alpha_n)\to0$ satisfies $\mathrm{err}(\alpha_n)\to0$.
--
--   This is realizable $H$-consistency of both losses. The case $\Phi=\exp$ of the $F_{\mathrm{sum}}$ loss is also published separately.
--
--   **Formalization Note.** The sum and the maximum over $y\ne y'$ are taken over all labels, with the term $y=y'$ set to $0$. Since $\Phi\ge0$ and there are at least two labels, this does not change their values. $\mathcal Y$ carries the discrete $\sigma$-algebra.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 3.2: 'we prove that the loss functions associated to F_max and F_sum are realizable H-consistent (see Long and Servedio [2013]) in the common cases where the exponential or logistic losses are used' (Appendix C, not available). Proved here for every Phi that is non-decreasing, nonnegative, tends to 0 at -infinity and has Phi(1) > 0 (covering exp and the logistic loss log(1+e^u)); base scorers valued in [0,1] as in Theorem 1

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Filter Topology

open Finset in
theorem deepboost_sum_max_losses_realizable_consistency {X L : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [DiscreteMeasurableSpace L] {N : ℕ}
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : Fin N → X × L → ℝ) (hmeas : ∀ j, Measurable (h j)) (h01 : ∀ j z, 0 ≤ h j z ∧ h j z ≤ 1)
    (Φ : ℝ → ℝ) (hΦm : Monotone Φ) (hΦ0 : ∀ u, 0 ≤ Φ u) (hΦlim : Tendsto Φ atBot (𝓝 0))
    (hΦ1 : 0 < Φ 1) :
    let f : (Fin N → ℝ) → X × L → ℝ := fun α z => ∑ j, α j * h j z
    let T : (Fin N → ℝ) → X × L → L → ℝ := fun α p y =>
      if y = p.2 then 0 else Φ (1 - (f α p - f α (p.1, y)))
    let ℛsum : (Fin N → ℝ) → ℝ := fun α => ∫ p, ∑ y : L, T α p y ∂D
    let ℛmax : (Fin N → ℝ) → ℝ := fun α => ∫ p, univ.sup' univ_nonempty (T α p) ∂D
    let err : (Fin N → ℝ) → ℝ := fun α => (D {p | ∃ y, y ≠ p.2 ∧ f α p ≤ f α (p.1, y)}).toReal
    (∀ α, err α ≤ ℛsum α / Φ 1 ∧ err α ≤ ℛmax α / Φ 1) ∧
    ((∃ α₀ : Fin N → ℝ, (∀ j, 0 ≤ α₀ j) ∧ err α₀ = 0) →
      ((∀ ε > 0, ∃ α : Fin N → ℝ, (∀ j, 0 ≤ α j) ∧ ℛsum α < ε) ∧
        ∀ αs : ℕ → Fin N → ℝ, Tendsto (fun n => ℛsum (αs n)) atTop (𝓝 0) →
          Tendsto (fun n => err (αs n)) atTop (𝓝 0)) ∧
      ((∀ ε > 0, ∃ α : Fin N → ℝ, (∀ j, 0 ≤ α j) ∧ ℛmax α < ε) ∧
        ∀ αs : ℕ → Fin N → ℝ, Tendsto (fun n => ℛmax (αs n)) atTop (𝓝 0) →
          Tendsto (fun n => err (αs n)) atTop (𝓝 0))) := by sorry

end FoundationsML.MultiClass
