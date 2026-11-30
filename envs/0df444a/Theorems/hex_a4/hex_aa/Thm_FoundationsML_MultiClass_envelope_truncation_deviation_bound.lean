-- Prove2me | Theorems.hex_a4.hex_aa.Thm_FoundationsML_MultiClass_envelope_truncation_deviation_bound
-- name    : FoundationsML.MultiClass.envelope_truncation_deviation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:51:42.845497+00:00
-- url     : https://prove2.me/theorems/a4aa5c67-afd9-45d8-890f-79ec4334ddd4
-- title:
--   Truncation: $|\nu f-\mu f|\le|\nu f_M-\mu f_M|+\nu(F1_{F>M})+\mu(F1_{F>M})$, tail $\to0$ (Koltchinskii–Panchenko, proof of Theorem 8)
-- statement:
--   This theorem is the truncation step that closes Koltchinskii and Panchenko's proof of Theorem 8. That theorem characterizes Glivenko–Cantelli classes through uniform convergence of empirical margin distributions in Lévy distance.
--
--   Let $\mu$ and $\nu$ be finite measures on a measurable space $S$; in the paper $\mu=P$ and $\nu=P_n$. Let $f$ be measurable with an envelope $F$, i.e. $|f(x)|\le F(x)$ for all $x$, where $F$ is measurable and integrable with respect to both $\mu$ and $\nu$. For $M\ge0$ let
--   $$
--   f_M=\max\{-M,\min\{M,f\}\}
--   $$
--   be the truncation of $f$ at level $M$. Then:
--
--   1. for every $M\ge0$,
--   $$
--   \Big|\int f\,d\nu-\int f\,d\mu\Big|\le\Big|\int f_M\,d\nu-\int f_M\,d\mu\Big|+\int F\,\mathbf 1_{\{F>M\}}\,d\nu+\int F\,\mathbf 1_{\{F>M\}}\,d\mu ;
--   $$
--   2. the tail term vanishes as the level grows:
--   $$
--   \int F\,\mathbf 1_{\{F>M\}}\,d\mu\longrightarrow0\qquad(M\to\infty).
--   $$
--
--   Taking suprema over $f\in\mathcal F$ in item 1 gives
--   $$
--   \|P_n-P\|_{\mathcal F}\le\|P_n-P\|_{\mathcal F_M}+P_n(F\mathbf 1_{\{F>M\}})+P(F\mathbf 1_{\{F>M\}}).
--   $$
--   By the strong law of large numbers, $P_n(F\mathbf 1_{\{F>M\}})\to P(F\mathbf 1_{\{F>M\}})$ almost surely, and item 2 makes this small for large $M$. Hence $\mathcal F_M\in GC(P)$ for all $M$, together with an integrable envelope, implies $\mathcal F\in GC(P)$. This is the "standard truncation argument" invoked at the end of the proof of Theorem 8.
--
--   **Formalization Note** $\mathbf 1_{\{F>M\}}F$ is written `Set.indicator {x | M < F x} F`. Item 1 is a per-function inequality; the supremum over the class is left to the application.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 4, proof of Theorem 8, p. 19: f_M = phi_M o f with phi_M the truncation at level M; 'The integrability of the envelope of the class F allows us to conclude the proof of (i) by a standard truncation argument'

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Filter Topology
theorem envelope_truncation_deviation_bound {S : Type} [MeasurableSpace S] (μ ν : Measure S) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (f F : S → ℝ) (hf : Measurable f) (hFm : Measurable F)
    (hFμ : Integrable F μ) (hFν : Integrable F ν) (hfF : ∀ x, |f x| ≤ F x) :
    (∀ M : ℝ, 0 ≤ M →
      |∫ x, f x ∂ν - ∫ x, f x ∂μ| ≤
        |∫ x, max (-M) (min M (f x)) ∂ν - ∫ x, max (-M) (min M (f x)) ∂μ| +
          ∫ x, Set.indicator {x | M < F x} F x ∂ν + ∫ x, Set.indicator {x | M < F x} F x ∂μ) ∧
    Tendsto (fun M : ℝ => ∫ x, Set.indicator {x | M < F x} F x ∂μ) atTop (𝓝 0) := by sorry

end FoundationsML.MultiClass
