-- Prove2me | Theorems.hex_8c.hex_6c.Thm_FoundationsML_MultiClass_concave_modulus_surrogate_to_classification_risk
-- name    : FoundationsML.MultiClass.concave_modulus_surrogate_to_classification_risk
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:11:01.96813+00:00
-- url     : https://prove2.me/theorems/8c6c28bd-8492-524f-ae6b-b8c5b83aaf77
-- title:
--   Concave modulus $\xi$ with $\xi(0^+)=0$ and $\mathbb E\,\Delta\ell\le\xi(\mathbb E\,\Delta W)$ (Zhang, Cor 26)
-- statement:
--   This is Corollary 26 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Appendix A). It inverts a positive convex calibration minorant to obtain a concave modulus $\xi$ with $\xi(0^+)=0$, which converts small excess surrogate risk into small excess classification risk. Together with Lemma 28 it yields Zhang's consistency Theorem 3.
--
--   **Setting.** Let $\zeta:\mathbb R\to\mathbb R$ be convex on $[0,\infty)$ with $\zeta(0)\le0$ and $\zeta(\varepsilon)>0$ for every $\varepsilon>0$. In Zhang's application, $\zeta=\zeta^\ast$ is the best convex minorant of $\Delta H$ (Proposition 25), and it is positive by Lemma 28. Let $M\ge0$ bound the weighted excess loss, i.e. $\Delta\ell/v\le M$; this is Zhang's boundedness assumption on $\ell(q,d)/v(q)$. Define
--   $$
--   \xi(\delta)=\sup\{\varepsilon\in[0,M]:\ \zeta(\varepsilon)\le\delta\}.
--   $$
--
--   **Statement.**
--
--   1. $\xi$ is concave on $[0,\infty)$.
--   2. $\xi(0)=0$.
--   3. $\xi(\delta)\to0$ as $\delta\to0^+$.
--   4. Let $(\mathcal X,\mu)$ be a probability space, $e\ge0$ the conditional excess loss, $v>0$ a weight with $\int v\,d\mu=1$ and $e\le Mv$, and $D$ the conditional excess surrogate loss. Assume the integrability conditions and the pointwise inequality $v\,\zeta(e/v)\le D$ of Theorem 24. Then
--   $$\int e\,d\mu\ \le\ \xi\Big(\int D\,d\mu\Big).$$
--
--   Item 4 is the corollary's bound $\mathbb E_X\Delta\ell\le\xi(\mathbb E_X\Delta W)$, and items 1–3 are the required properties of $\xi$. In particular, if the excess surrogate risk tends to $0$, then so does the excess classification risk, uniformly over all distributions.
--
--   **Formalization Note.** The pointwise inequality is the hypothesis of Theorem 24, imported from the platform theorem `weighted_jensen_surrogate_regret_transfer`. Restricting $\varepsilon$ to $[0,M]$ makes $\xi$ finite. This is where Zhang's boundedness of $\ell/v$ enters: it makes $\Delta H=+\infty$ beyond $M$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Appendix A, Corollary 26 and its proof (xi(delta) = sup{eps : zeta*(eps) <= delta}), via Theorem 24

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Filter Topology

theorem concave_modulus_surrogate_to_classification_risk (ζ : ℝ → ℝ) (hconv : ConvexOn ℝ (Set.Ici 0) ζ) (hζ0 : ζ 0 ≤ 0)
    (hζpos : ∀ ε, 0 < ε → 0 < ζ ε) (M : ℝ) (hM : 0 ≤ M) :
    let ξ : ℝ → ℝ := fun δ => sSup {ε | 0 ≤ ε ∧ ε ≤ M ∧ ζ ε ≤ δ}
    ConcaveOn ℝ (Set.Ici 0) ξ ∧ ξ 0 = 0 ∧ Tendsto ξ (𝓝[≥] 0) (𝓝 0) ∧
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (e v D : X → ℝ),
      (∀ x, 0 ≤ e x) → (∀ x, 0 < v x) → (∀ x, e x ≤ M * v x) → ∫ x, v x ∂μ = 1 →
      Integrable e μ → Integrable v μ → Integrable D μ →
      Integrable (fun x => v x * ζ (e x / v x)) μ →
      (∀ x, v x * ζ (e x / v x) ≤ D x) →
      ∫ x, e x ∂μ ≤ ξ (∫ x, D x ∂μ) := by sorry

end FoundationsML.MultiClass
