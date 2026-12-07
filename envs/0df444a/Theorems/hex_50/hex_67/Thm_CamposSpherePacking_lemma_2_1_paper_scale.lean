-- Prove2me | Theorems.hex_50.hex_67.Thm_CamposSpherePacking_lemma_2_1_paper_scale
-- name    : CamposSpherePacking.lemma_2_1_paper_scale
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T19:50:17.99056+00:00
-- url     : https://prove2.me/theorems/50673270-489d-5067-91b2-5d2907867b81
-- title:
--   Lemma 2.1 — finite discretization with controlled degrees (paper's scale)
-- statement:
--   For every $d \ge 1000$ and every bounded measurable region $\Omega \subseteq \mathbb{R}^d$, there are a radius $r$ whose ball about the origin has volume one and a finite set $X \subseteq \Omega$ with $|X| \ge (1 - 1/d)\,\Delta\,2^{-d}\operatorname{Vol}(\Omega)$, where $\Delta = (\sqrt{d}/(4\log d))^d$. In the graph on $X$ joining distinct points at distance at most $2r$, every vertex has degree at most $\Delta(1 + \Delta^{-1/3})$ and every distinct pair has at most $\Delta \exp(-(\log d)^2/8)$ common neighbors. The Lean statement represents the finite set cardinality and region volume in real arithmetic. (Replaces `CamposSpherePacking.lemma_2_1`, which used the mis-scaled constant $\left(d/(4\log d)\right)^{d/2}$ in place of the paper's $\Delta = (\sqrt{d}/(4\log d))^d$; the old theorem is deprecated.)
-- source:
--   M. Campos, M. Jenssen, M. Michelen, and J. Sahasrabudhe, "A new lower bound for sphere packing," arXiv:2312.10026, Lemma 2.1, https://arxiv.org/abs/2312.10026

import Definitions.hex_6f.hex_5b.Def_CamposSpherePacking_candidateConflictNeighbors
import Definitions.hex_9a.hex_76.Def_CamposSpherePacking_paperDiscretizationDegreeScale
open scoped ENNReal

namespace CamposSpherePacking

theorem lemma_2_1_paper_scale (d : ℕ) (hd : 1000 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩbounded : Bornology.IsBounded Ω) (hΩmeasurable : MeasurableSet Ω) :
    ∃ r : ℝ,
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
        (1 : ℝ≥0∞) ∧
      ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
        (∀ x ∈ X, x ∈ Ω) ∧
        (1 - 1 / (d : ℝ)) * paperDiscretizationDegreeScale d /
            (2 : ℝ) ^ d * (MeasureTheory.volume Ω).toReal ≤
          (X.card : ℝ) ∧
        (∀ x ∈ X,
          ((candidateConflictNeighbors X r x).card : ℝ) ≤
            paperDiscretizationDegreeScale d *
              (1 + Real.rpow (paperDiscretizationDegreeScale d) (-1 / 3 : ℝ))) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
          ((candidateConflictNeighbors X r x ∩
            candidateConflictNeighbors X r y).card : ℝ) ≤
              paperDiscretizationDegreeScale d *
                Real.exp (- (Real.log (d : ℝ)) ^ 2 / 8)) := by
  sorry

end CamposSpherePacking
