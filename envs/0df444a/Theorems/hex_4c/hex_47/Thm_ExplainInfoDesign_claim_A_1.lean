-- Prove2me | Theorems.hex_4c.hex_47.Thm_ExplainInfoDesign_claim_A_1
-- name    : ExplainInfoDesign.claim_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:05.437953+00:00
-- url     : https://prove2.me/theorems/4c47043e-99a4-5d23-92c9-3ec909454a6c
-- title:
--   Claim A.1 — under the uniform prior a signal of probability p has posterior mean in [p/2, 1 − p/2]
-- statement:
--   **Claim A.1.** Under the uniform prior on $[0,1]$, for any signal $s$ sent with total probability $p\in(0,1]$, its posterior mean $\mu_s$ satisfies $\frac p2\le\mu_s\le1-\frac p2$.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: p ∈ (0, 1] → 0 < p; reason: p ≤ 1 holds for every signal of a scheme
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Claim A.1, p. 26 (PDF 27)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Claim A.1** (arXiv:2508.14196v4, p. 26). Under the uniform prior on `[0, 1]`, for any
signal `s` sent with total probability `p ∈ (0, 1]`, its posterior mean satisfies
`p/2 ≤ μ_s ≤ 1 - p/2`. (`p ≤ 1` holds for every signal.) -/
theorem claim_A_1 {K : ℕ} (π : Scheme ℝ K) (s : Fin K) (hp : 0 < sigProb unifUnit π s) :
    sigProb unifUnit π s / 2 ≤ postMean unifUnit π s ∧
      postMean unifUnit π s ≤ 1 - sigProb unifUnit π s / 2 := by sorry

end ExplainInfoDesign
