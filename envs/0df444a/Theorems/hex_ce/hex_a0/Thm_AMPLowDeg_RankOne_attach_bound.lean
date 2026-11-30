-- Prove2me | Theorems.hex_ce.hex_a0.Thm_AMPLowDeg_RankOne_attach_bound
-- name    : AMPLowDeg.RankOne.attach_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:29:11.889574+00:00
-- url     : https://prove2.me/theorems/cea088e4-a918-44e3-b73d-8689d61cb7e9
-- title:
--   Contribution of all forests attached to a multigraph
-- statement:
--   Let $s>0$ with $\mathbb E[\eta_s(H)^2]\le s$, let $r$ be the root and $\alpha$ any multigraph, and $V_0=V(\alpha)\cup\{r\}$. Then
--
--   $$\sum_{\substack{F\text{ attached to }V_0\\|F|\le D-|\alpha|}}\frac{\mathbb E[A_{\alpha+F}(\theta)^2]}{n^{|\alpha+F|}(\alpha+F)!}\ \le\ \frac{\mathbb E[C_\alpha(H)^2]}{n^{|\alpha|}\alpha!}.$$
--
--   For $\alpha=0$ this is the rooted-tree bound of Lemma 2.4; for a rooted core it is the per-core step of Lemma 6.1 (6.4) followed by the multivariate Hermite–Bessel inequality.
--
--   **Formalization Note** The root vertex (the paper's vertex $1$) is an arbitrary `r : Fin n`; the auxiliary channel is `R = \sqrt s\,\theta+Z` at an arbitrary strength $s>0$ (the paper takes $s=q_{\mathrm{AMP}}$).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Lemma 2.4 (p. 8, proof pp. 13-14) and proof of Lemma 6.1 (pp. 14-16)

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem attach_bound (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n D : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s)
    (hF : ∫ p, (eta π s (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂(π.prod (gaussianReal 0 1)) ≤ s)
    (α : Edge n → ℕ) :
    ∑ F ∈ (multiIdx n (D - absIdx α)).filter (fun F => Attached (vertexSet α ∪ {r}) F),
        (∫ w, (Aaux π s r (α + F) w) ^ 2 ∂(chanLaw π n)) /
          ((n : ℝ) ^ absIdx (α + F) * (factIdx (α + F) : ℝ)) ≤
      (∫ w, (Ccum π s r α (Hfield s w)) ^ 2 ∂(chanLaw π n)) /
          ((n : ℝ) ^ absIdx α * (factIdx α : ℝ)) := by sorry

end AMPLowDeg.RankOne
