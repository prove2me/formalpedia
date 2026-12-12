-- Prove2me | Theorems.hex_d9.hex_0a.Thm_ExPostPrivacy_tilt
-- name    : ExPostPrivacy.tilt
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:02:16.853243+00:00
-- url     : https://prove2.me/theorems/d90a3336-b34a-5364-b64e-d1b8b46a8050
-- title:
--   A change of Gaussian mean at a causal stop
-- statement:
--   Exponential tilting of the stopped law at $a$ by $rL-r(r+1)\|a-b\|^2/(2t)$ yields exactly the stopped law at $a+r(a-b)$ for every real $r$.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Theorem 3.4, Rogers et al. https://arxiv.org/pdf/2306.13824 §6, change-of-measure exercise

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem tilt {d : ℕ} (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ)
    (s : Stop d) (a b : Vec d) (r : ℝ) :
    (s.law μ a).withDensity (fun y => ENNReal.ofReal (Real.exp
      (r * driftLoss (g.t y.1) (a-b) (y.2 y.1 - a) -
       r * (r+1) * square (a-b) / (2 * g.t y.1)))) =
      s.law μ (a + r • (a-b)) := by sorry

end ExPostPrivacy
