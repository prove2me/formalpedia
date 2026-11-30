-- Prove2me | Theorems.hex_c4.hex_e1.Thm_MetricTSPSublinear_claim_9_11_upper
-- name    : MetricTSPSublinear.claim_9_11_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:03:44.942405+00:00
-- url     : https://prove2.me/theorems/c4e16471-b15e-4046-a161-01a4301fa4f9
-- title:
--   Claim 9.11, (15)-(16): $\mathbb E[Z]\le2\mu(G)+\varepsilon U^*/8$
-- statement:
--   The upper half of inequality (15) in the proof of **Claim 9.11** of Azarmehr–Behnezhad:
--   $$\mathbb E[Z]\le\varepsilon U^*/8+\mathbb E[|N(I)|+2\mu(H)]\le\varepsilon U^*/8+\mathbb E[(x+y)+2(|W|-x)]=\varepsilon U^*/8+2\mu(G)+\mathbb E[y-x],$$
--   "where (16) follows from the fact that $W\setminus(X\cup X')$, which has size at most $|W|-x$, is a vertex cover for $H$. Therefore, it suffices to show that $\mathbb E[y]\le\mathbb E[x]$."
--
--   Here $Z=|N(I)|+2\widehat\mu_H$ for one execution of the peeling and RGMM phases. $W$ is a minimum vertex cover of the double cover $G$, so $|W|=\mu(G)$, and $x=|N(I)\cap W|$, $y=|N(I)\setminus W|$.
--
--   **Setting.** On a probability space, let $|N(I)|$, $x$, $y$, $\mu(H)$ and $\widehat\mu_H$ be random variables, with $x,y,\mu(H),\widehat\mu_H$ integrable, and let $\mu(G)$, $U^*$, $\varepsilon$ be reals. Assume
--
--   1. $|N(I)|=x+y$;
--   2. (vertex cover) $\mu(H)\le\mu(G)-x$ pointwise;
--   3. (expectation step, `claim_9_11_expectation_step`) $\mathbb E[\widehat\mu_H]\le\mathbb E[\mu(H)]+\varepsilon U^*/16$;
--   4. (symmetry of pivot sampling) $\mathbb E[y]\le\mathbb E[x]$.
--
--   **Claim.**
--   $$\mathbb E\bigl[|N(I)|+2\widehat\mu_H\bigr]\ \le\ 2\mu(G)+\frac{\varepsilon U^*}{8}.$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, proof of Claim 9.11, upper bound, eq. (16) (pp.41-42)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_11_upper {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (NI x y muH muHat : Ω → ℝ) (muG Ustar ε : ℝ)
    (hx : MeasureTheory.Integrable x P) (hy : MeasureTheory.Integrable y P)
    (hH : MeasureTheory.Integrable muH P) (hHat : MeasureTheory.Integrable muHat P)
    (hNI : ∀ ω, NI ω = x ω + y ω)
    (hcover : ∀ ω, muH ω ≤ muG - x ω)
    (hstep : ∫ ω, muHat ω ∂P ≤ ∫ ω, muH ω ∂P + ε * Ustar / 16)
    (hyx : ∫ ω, y ω ∂P ≤ ∫ ω, x ω ∂P) :
    ∫ ω, (NI ω + 2 * muHat ω) ∂P ≤ 2 * muG + ε * Ustar / 8 := by sorry

end MetricTSPSublinear
