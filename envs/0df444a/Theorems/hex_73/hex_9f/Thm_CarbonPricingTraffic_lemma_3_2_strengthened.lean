-- Prove2me | Theorems.hex_73.hex_9f.Thm_CarbonPricingTraffic_lemma_3_2_strengthened
-- name    : CarbonPricingTraffic.lemma_3_2_strengthened
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:57:30.864625+00:00
-- url     : https://prove2.me/theorems/739f0d4c-dceb-540b-9134-133bf8601b8d
-- title:
--   Lemma 3.2, second case sharpened: $(\gamma^2A/2, 1/2)$-smoothness
-- statement:
--   Let $\mathcal P$ be the commodity–path pairs of an instance and let $c:\mathbb R^{\mathcal P}_{\ge0}\to\mathbb R^{\mathcal P}_{\ge0}$ satisfy the hypotheses of Lemma 3.2: $c$ is continuously differentiable with Jacobian $\mathrm Jc$, the symmetric part $S(x)=\tfrac12(\mathrm Jc(x)+\mathrm Jc(x)^\top)$ is positive definite, and for constants $A\ge1$, $\gamma\ge1$,
--
--   $$v^\top S(x)\,v\le A\cdot v^\top S(y)\,v,\qquad \big\|S(x)^{-1/2}\,\mathrm Jc(x)\,S(x)^{-1/2}\big\|_2\le\gamma\qquad(x,y\ge0,\ v\in\mathbb R^{\mathcal P}).$$
--
--   If $\gamma^2A\ge2$, then $c$ is $\big(\tfrac{\gamma^2A}{2},\tfrac12\big)$-smooth:
--
--   $$\langle c(x),y\rangle\le\frac{\gamma^2A}{2}\,\langle c(y),y\rangle+\frac12\,\langle c(x),x\rangle\qquad\text{for all feasible flows }x,y,$$
--
--   so that $\alpha/(1-\beta)=\gamma^2A$. Moreover, $\gamma^2A\le\gamma^2A^2-2(A-1)$, the value in the second case of Lemma 3.2.
--
--   This sharpens the second case of Lemma 3.2: there the constants are $(\gamma^2A^2/2-A+1,\,1/2)$ with $\alpha/(1-\beta)=\gamma^2A^2-2(A-1)$. The difference is $(A-1)(\gamma^2A-2)\ge0$, which is strictly positive whenever $A>1$ and $\gamma^2A>2$. Through Corollary 3.2, the implementability factor of such a class is therefore at most $\gamma^2A$.
--
--   **Formalization Note.** The hypotheses are encoded exactly as in `lemma_3_2`: `Jc` is the derivative within the orthant, and the operator-norm bound is stated in its equivalent bilinear form $(u^\top\mathrm Jc(x)v)^2\le\gamma^2(u^\top S(x)u)(v^\top S(x)v)$.
-- source:
--   Strengthening of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 3.2 (p. 16), second case

import Mathlib
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Strengthened second case of Lemma 3.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 3.2, p. 16). Under the hypotheses of
`lemma_3_2`, if `γ²A ≥ 2` then `c` is `(γ²A/2, 1/2)`-smooth, so `α/(1−β) = γ²A`; this improves the
paper's `(γ²A²/2 − A + 1, 1/2)` and `γ²A² − 2(A − 1)` whenever `A > 1`. Hypotheses are encoded as
in `lemma_3_2` (`Jc` the derivative within the orthant, the operator-norm bound in its equivalent
bilinear form). -/
theorem lemma_3_2_strengthened (N : Inst) (c : N.Flow → N.Flow)
    (Jc : N.Flow → N.Flow →L[ℝ] N.Flow)
    (hderiv : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) →
      HasFDerivWithinAt c (Jc x) {z : N.Flow | ∀ ip, 0 ≤ z ip} x)
    (hcont : ContinuousOn Jc {z : N.Flow | ∀ ip, 0 ≤ z ip})
    (hnonneg : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ ip, 0 ≤ c x ip)
    (hpd : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ v : N.Flow, v ≠ 0 →
      0 < ∑ ip, v ip * Jc x v ip)
    (A γ : ℝ) (hA : 1 ≤ A) (hγ : 1 ≤ γ) (hcase : 2 ≤ γ ^ 2 * A)
    (hnonlin : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) → ∀ v : N.Flow,
      ∑ ip, v ip * Jc x v ip ≤ A * ∑ ip, v ip * Jc y v ip)
    (hasym : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ u v : N.Flow,
      (∑ ip, u ip * Jc x v ip) ^ 2 ≤
        γ ^ 2 * (∑ ip, u ip * Jc x u ip) * (∑ ip, v ip * Jc x v ip)) :
    IsSmooth N c (γ ^ 2 * A / 2) (1 / 2) ∧ (γ ^ 2 * A / 2) / (1 - 1 / 2) = γ ^ 2 * A ∧
      γ ^ 2 * A ≤ γ ^ 2 * A ^ 2 - 2 * (A - 1) := by sorry

end CarbonPricingTraffic
