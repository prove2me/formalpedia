-- Prove2me | Theorems.hex_76.hex_c4.Thm_ExPostPrivacy_theorem_4
-- name    : ExPostPrivacy.theorem_4
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:01:34.209891+00:00
-- url     : https://prove2.me/theorems/76c45b2a-ab02-5865-a320-520247fa8ead
-- title:
--   Theorem 4 — Brownian privacy loss and its projection bound
-- statement:
--   With $h=a-b$, terminal noise $z$ under $a$, time $t$ and $\|h\|_2\le\Delta$, the full and terminal losses agree and equal $\|h\|_2^2/(2t)+\langle h,z\rangle/t$. This is bounded by $\Delta^2/(2t)+(\Delta/t)\max\{\langle h,z\rangle/\|h\|_2,0\}$.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 4, p. 10, signed first-minus-second shift

import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem theorem_4 {d : ℕ} (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ)
    (s : Stop d) (a b : Vec d) (Δ : ℝ) (hΔ : Real.sqrt (square (a-b)) ≤ Δ) :
    let P := s.law μ a
    let Q := s.law μ b
    Reduces P Q ∧
    ∀ᵐ y ∂P, let t := g.t y.1
             let z := y.2 y.1 - a
             logRatio P Q y = driftLoss t (a-b) z ∧
             logRatio P Q y ≤ Δ^2 / (2*t) + Δ / t * max (along (a-b) z) 0 := by sorry

end ExPostPrivacy
