-- Prove2me | Theorems.hex_4b.hex_2f.Thm_ExPostPrivacy_lemma_A_1
-- name    : ExPostPrivacy.lemma_A_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:01:03.831264+00:00
-- url     : https://prove2.me/theorems/4b2fea70-10d4-5e58-b516-43f41ae92e2b
-- title:
--   Lemma A.1 — Exact stopped Laplace privacy loss
-- statement:
--   For independent reverse differences and Laplace terminal marginals, the final pair carries all the loss. For $h=a-b$ with $\|h\|_1\le\Delta$, terminal noise $z$ and scale $t$, the loss equals $(\|z+h\|_1-\|z\|_1)/t\le\Delta/t$.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Appendix A, Lemma A.1, p. 23

import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem lemma_A_1 {d : ℕ} (g : Schedule) (μ : Measure (Trace d)) (hm : LaplaceMarginals g μ)
    (s : Stop d) (a b : Vec d) (Δ : ℝ) (hΔ : taxicab (a-b) ≤ Δ) :
    let P := s.law μ a
    let Q := s.law μ b
    Reduces P Q ∧
    ∀ᵐ y ∂P, let t := g.t y.1
             let z := y.2 y.1 - a
             logRatio P Q y = (taxicab (z + (a-b)) - taxicab z) / t ∧
             logRatio P Q y ≤ Δ / t := by sorry

end ExPostPrivacy
