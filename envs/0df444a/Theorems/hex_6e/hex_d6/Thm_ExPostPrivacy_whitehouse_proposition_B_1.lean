-- Prove2me | Theorems.hex_6e.hex_d6.Thm_ExPostPrivacy_whitehouse_proposition_B_1
-- name    : ExPostPrivacy.whitehouse_proposition_B_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:56:25.552567+00:00
-- url     : https://prove2.me/theorems/6ed6ddad-5f90-5409-b5db-5dbdbb2b3442
-- title:
--   Whitehouse Proposition B.1 — Change of mean at a stop
-- statement:
--   Weight the stopped law at mean $b$ by the Gaussian density at mean $a$ divided by that at $b$, evaluated at the selected time and last vector. This gives the full stopped law at $a$.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Proposition B.1, pp. 14–15 and 20–21

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_proposition_B_1 {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (s : Stop d) (a b : Vec d) :
    let P := stopped T B μ s a
    let Q := stopped T B μ s b
    P = Q.withDensity (fun y => ENNReal.ofReal
      (normalAt a (whenSeen T y) (y.2 y.1) / normalAt b (whenSeen T y) (y.2 y.1))) := by sorry

end ExPostPrivacy
