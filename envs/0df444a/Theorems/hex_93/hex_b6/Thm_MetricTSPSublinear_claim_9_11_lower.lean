-- Prove2me | Theorems.hex_93.hex_b6.Thm_MetricTSPSublinear_claim_9_11_lower
-- name    : MetricTSPSublinear.claim_9_11_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:38:09.769359+00:00
-- url     : https://prove2.me/theorems/93b6ac98-ef30-519b-a128-33e9761ba0eb
-- title:
--   Claim 9.11, (15): $\mathbb E[Z]\ge\mu(G)-5\varepsilon U^*/4$
-- statement:
--   The lower half of inequality (15) in the proof of **Claim 9.11** of Azarmehr–Behnezhad: "$\mu(G)-\frac{5\varepsilon U^*}{4}\le\mathbb E[Z]$". The paper argues: "removing any $k$ vertices from a graph decreases its maximum matching size by at most $k$. Therefore, considering removing $N(I)$ and $X'$, it holds that $\mu(H)\ge\mu(G)-|N(I)|-|X'|$. The lower bound then follows by plugging in $\mu(H)\le2\widehat\mu_H+\varepsilon U^*/8$ and $|X'|\le\varepsilon U^*$."
--
--   Here $Z=|N(I)|+2\widehat\mu_H$. The estimator guarantee $\mu(H)\le2\widehat\mu_H+\varepsilon U^*/8$ holds on its success event, whose complement has probability at most $\varepsilon/8$ (as in the upper half). This accounts for the final $\varepsilon U^*/8$ in the constant $\frac54=1+\frac18+\frac18$.
--
--   **Setting.** On a probability space, let $|N(I)|$, $|X'|$, $\mu(H)$, $\widehat\mu_H$ be random variables, with $|N(I)|$ and $\widehat\mu_H$ integrable. Let $G$ be a measurable event, and let $\mu(G)$, $U^*\ge0$, $\varepsilon\ge0$ be reals. Assume
--
--   1. (vertex deletion) $\mu(H)\ge\mu(G)-|N(I)|-|X'|$;
--   2. $|X'|\le\varepsilon U^*$;
--   3. (estimator, on $G$) $\mu(H)\le2\widehat\mu_H+\varepsilon U^*/8$;
--   4. $\widehat\mu_H\ge0$ and $\mu(H)\le U^*$ everywhere;
--   5. $\mathbb P(G^{\mathrm c})\le\varepsilon/8$.
--
--   **Claim.**
--   $$\mathbb E\bigl[|N(I)|+2\widehat\mu_H\bigr]\ \ge\ \mu(G)-\frac{5\,\varepsilon U^*}{4}.$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, proof of Claim 9.11, lower bound in (15) (p.41)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_11_lower {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (NI Xp muH muHat : Ω → ℝ) (muG Ustar ε : ℝ) (G : Set Ω) (hG : MeasurableSet G)
    (hNI : MeasureTheory.Integrable NI P)
    (hHat : MeasureTheory.Integrable muHat P)
    (hU : 0 ≤ Ustar) (hε : 0 ≤ ε)
    (hdel : ∀ ω, muG - NI ω - Xp ω ≤ muH ω)
    (hXp : ∀ ω, Xp ω ≤ ε * Ustar)
    (hgood : ∀ ω ∈ G, muH ω ≤ 2 * muHat ω + ε * Ustar / 8)
    (hhat0 : ∀ ω, 0 ≤ muHat ω) (hHle : ∀ ω, muH ω ≤ Ustar)
    (hfail : P.real Gᶜ ≤ ε / 8) :
    muG - 5 * (ε * Ustar) / 4 ≤ ∫ ω, (NI ω + 2 * muHat ω) ∂P := by sorry

end MetricTSPSublinear
