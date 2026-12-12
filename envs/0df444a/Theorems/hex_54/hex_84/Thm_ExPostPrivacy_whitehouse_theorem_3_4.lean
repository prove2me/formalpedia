-- Prove2me | Theorems.hex_54.hex_84.Thm_ExPostPrivacy_whitehouse_theorem_3_4
-- name    : ExPostPrivacy.whitehouse_theorem_3_4
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:57:04.861298+00:00
-- url     : https://prove2.me/theorems/548473ef-a2ca-502c-822a-a92edda869b1
-- title:
--   Whitehouse Theorem 3.4 — Loss along a Brownian projection
-- statement:
--   At the selected time $t$, the loss under the first mean is $\|h\|^2/(2t)+\|h\|W_t/t$ for $h=a-b$. When $h\ne0$ the normalized projection $W$ is standard scalar Brownian motion. Replacing the norm by its upper bound and the projection by its positive part bounds the loss.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Theorem 3.4, pp. 6 and 21

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_theorem_3_4 {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (s : Stop d) (a b : Vec d) (D : ℝ) (hD : Real.sqrt (square (a-b)) ≤ D) :
    let W := fun t w => along (a-b) (B t w)
    let P := stopped T B μ s a
    let Q := stopped T B μ s b
    P ≪ Q ∧ Q ≪ P ∧ (a ≠ b → IsBrownianReal W μ) ∧
    (∀ᵐ w ∂μ, let y := s.observe (sample T B a w)
              let t := T.time y.1 y.2
              logRatio P Q y = square (a-b) / (2*(t : ℝ)) +
                Real.sqrt (square (a-b)) / (t : ℝ) * W t w ∧
              logRatio P Q y ≤ D^2 / (2*(t : ℝ)) + D/(t : ℝ) * max (W t w) 0) := by sorry

end ExPostPrivacy
