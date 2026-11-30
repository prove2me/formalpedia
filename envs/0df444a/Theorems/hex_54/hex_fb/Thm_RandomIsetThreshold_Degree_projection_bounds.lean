-- Prove2me | Theorems.hex_54.hex_fb.Thm_RandomIsetThreshold_Degree_projection_bounds
-- name    : RandomIsetThreshold.Degree.projection_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:54:12.805457+00:00
-- url     : https://prove2.me/theorems/54fb5fe1-7f99-48c9-a833-106f4c7259ce
-- title:
--   Low-degree Fourier projection: degree, norm and approximation bounds
-- statement:
--   Let $n,r\ge 0$ and let $p\in(0,1)$. Write $H_{n,p}$ for the binomial $r$-uniform hypergraph on $[n]$, viewed as a random point of the cube $\{0,1\}^{\binom{[n]}{r}}$ with independent $\mathrm{Bernoulli}(p)$ coordinates. For a deterministic function $h:\{0,1\}^{\binom{[n]}{r}}\to\mathbb R^n$ and an integer $D\ge 0$, let
--
--   $$h^{\le D}(G)=\sum_{F\subseteq\binom{[n]}{r},\,|F|\le D}\widehat h(F)\,\chi_F(G),\qquad \chi_F(G)=\prod_{e\in F}\frac{1_{\{e\in E(G)\}}-p}{\sqrt{p(1-p)}},$$
--
--   be its degree-$\le D$ projection in the $p$-biased Fourier basis, taken coordinatewise, where $\widehat h(F)=\mathbb E[h(H_{n,p})\chi_F(H_{n,p})]\in\mathbb R^n$. Then:
--
--   1. every coordinate of $h^{\le D}$ agrees on the cube with a real polynomial of total degree at most $D$ in the edge indicators;
--   2. $\mathbb E\|h^{\le D}(H_{n,p})\|_2^2\le\mathbb E\|h(H_{n,p})\|_2^2$;
--   3. the approximation error is controlled by the influence:
--
--   $$(D+1)\,\mathbb E\|h^{\le D}(H_{n,p})-h(H_{n,p})\|_2^2\le\mathcal I(h),\qquad \mathcal I(h)=\tfrac12\sum_{e}\mathbb E\|h(H_{n,p})-h(H^{(e)}_{n,p})\|_2^2,$$
--
--   where $H^{(e)}_{n,p}$ resamples only the status of the potential edge $e$.
--
--   This is the Fourier part of Theorem 2.1 (inequalities (18)–(19)); combined with Markov's inequality it shows that the low-degree projection of a low-influence selector is close to the selected set.
--
--   **Formalization Note** The moments are $\mathbb R_{\ge0}^\infty$-valued lower integrals against Mathlib's Bernoulli product law; the projection is the published coordinatewise `fourierProjection`.
-- source:
--   Cho–Warnke, Algorithmic thresholds for finding large independent sets in random graphs, STOC 2027 submission #260, Section 2.2, pp. 7–8, equations (17)–(19); Appendix A.1, equations (72) and (74), p. 23

import Mathlib
import Definitions.hex_fa.hex_0d.Def_RandomIsetThreshold_Degree_SelectorFourier

open MeasureTheory
open scoped ENNReal BigOperators

namespace RandomIsetThreshold.Degree

theorem projection_bounds (n r : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1)
    (h : Cube n r → Vector n) (D : ℕ) :
    DegreeLE (fourierProjection p D h) (D : ℝ) ∧
    detNormMoment p (fourierProjection p D h) ≤ detNormMoment p h ∧
    ((D : ℝ≥0∞) + 1) *
        ∫⁻ G, ENNReal.ofReal (sqDist (fourierProjection p D h G) (h G)) ∂(graphLaw n r p) ≤
      detInfluence p h := by sorry

end RandomIsetThreshold.Degree
