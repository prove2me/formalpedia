-- Prove2me | Theorems.hex_75.hex_47.Thm_AMPLowDeg_RankOne_cert_bound
-- name    : AMPLowDeg.RankOne.cert_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:40.952519+00:00
-- url     : https://prove2.me/theorems/7547bb2b-98bf-5b9b-8c78-77095f27865c
-- title:
--   Conditional-cumulant lower bound for one coordinate (general root)
-- statement:
--   Let $s>0$ and $R=\sqrt s\theta+Z$. For every polynomial $f$ of total degree at most $D$ in the upper-triangular observations $Y$ of model (1.1),
--
--   $$\mathbb E\big[(f(Y)-\theta_r)^2\big]\ \ge\ m_2-\sum_{|\alpha|\le D}\frac{\mathbb E[A_\alpha(\theta)^2]}{n^{|\alpha|}\alpha!}.$$
--
--   This is the coordinatewise content of Lemma 2.2 (via the certificate $u=\sum_\alpha A_\alpha(\theta)h_\alpha(W)/\sqrt{n^{|\alpha|}\alpha!}$ of Appendix B).
--
--   **Formalization Note** The root vertex (the paper's vertex $1$) is an arbitrary `r : Fin n`; the auxiliary channel is `R = \sqrt s\,\theta+Z` at an arbitrary strength $s>0$ (the paper takes $s=q_{\mathrm{AMP}}$).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Lemma 2.2, eq. (2.11), p. 8; Appendix B, pp. 25-27

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem cert_bound (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n D : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s) (f : MvPolynomial (Edge n) ℝ)
    (hf : f.totalDegree ≤ D) :
    ENNReal.ofReal (m2 π - ∑ α ∈ multiIdx n D,
        (∫ w, (Aaux π s r α w) ^ 2 ∂(chanLaw π n)) / ((n : ℝ) ^ absIdx α * (factIdx α : ℝ))) ≤
      ∫⁻ w, ENNReal.ofReal ((MvPolynomial.eval (obs w.1 w.2) f - w.1 r) ^ 2) ∂(modelLaw π n) := by
  sorry

end AMPLowDeg.RankOne
