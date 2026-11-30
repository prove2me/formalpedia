-- Prove2me | Theorems.hex_5f.hex_7f.Thm_GirthFiltering_RandomFiltering_positive_threshold_tail
-- name    : GirthFiltering.RandomFiltering.positive_threshold_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:11.78228+00:00
-- url     : https://prove2.me/theorems/5f7f07ea-6349-4e3f-9e22-5f66f5cf379d
-- title:
--   Theorem 3.1 for the contracted positive core
-- statement:
--   Let $G$ be an admissible input whose preprocessing answers *positive* with $n'$ contracted vertices and $m'$ positive edges. Sample independent labels $X_e\sim\mathrm{Exp}(\ell(e))$ for positive edges (zero-weight edges carry label $+\infty$) and let $T$ be the critical threshold. Then the label law is a probability measure, $0<g<\infty$, $T$ is measurable, almost surely $0<T<\infty$, and
--   $$e^{-tg}\le\Pr[T\ge t]\quad(t\ge0),\qquad \Pr[T\ge t]\le 2m'n'(2m'+1)\,e^{-tg}\quad(t\in\mathbb R).$$
--
--   This is the form of Theorem 3.1 used by the estimator: the counting constant is computed on the contracted multigraph actually processed by the algorithm.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Theorem 3.1 and its proof, pp. 5-6

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem positive_threshold_tail (G : WeightedGraph) (hG : Admissible G)
    (nv : ℕ) (es : List ActiveEdge) (hp : (runCharged (prepare G)).1 = .positive nv es) :
    MeasureTheory.IsProbabilityMeasure (inputLabelLaw G) ∧
    0 < girth G ∧ girth G < ⊤ ∧
    Measurable (fun X : Fin G.q → ℝ => criticalThreshold G (zeroExtendedLabels G X)) ∧
    (∀ᵐ X ∂(inputLabelLaw G), (0 : EReal) < criticalThreshold G (zeroExtendedLabels G X) ∧
       criticalThreshold G (zeroExtendedLabels G X) < ⊤) ∧
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal (Real.exp (-t * (girth G).toReal)) ≤
       inputLabelLaw G {X | (t : EReal) ≤ criticalThreshold G (zeroExtendedLabels G X)}) ∧
    (∀ t : ℝ, inputLabelLaw G {X | (t : EReal) ≤ criticalThreshold G (zeroExtendedLabels G X)} ≤
       ENNReal.ofReal (2 * (es.length : ℝ) * (nv : ℝ) * (2 * (es.length : ℝ) + 1) *
         Real.exp (-t * (girth G).toReal))) := by sorry

end GirthFiltering.RandomFiltering
