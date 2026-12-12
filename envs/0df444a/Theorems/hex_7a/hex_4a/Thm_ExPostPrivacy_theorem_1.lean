-- Prove2me | Theorems.hex_7a.hex_4a.Thm_ExPostPrivacy_theorem_1
-- name    : ExPostPrivacy.theorem_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:05:37.097162+00:00
-- url     : https://prove2.me/theorems/7a4a364a-63c5-5352-b5be-238ddddeb145
-- title:
--   Theorem 1 — Optimal concurrent composition of interactive mechanisms
-- statement:
--   Assume $k\ge 1$ mechanisms on the same database are individually $(\varepsilon_i,\delta_i)$-DP for every stand-alone strategy in both directions. Every adaptive interleaving satisfies $(E,\delta_*(E))$-DP for every $E\ge0$, where $\delta_*$ is the optimal sequential privacy profile. The target uses standard Borel request and answer spaces and the entire transcript.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 1 and Definitions 2.6–2.7, p. 5. Lyu, https://arxiv.org/pdf/2207.09397#page=2 and Murtagh and Vadhan, Theorem 1.5, https://arxiv.org/pdf/1507.03113#page=3

import Definitions.hex_17.hex_b4.Def_ExPostPrivacy_Concurrent

open PrivInfoHier.Main

namespace ExPostPrivacy

theorem theorem_1 {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    {k : ℕ} (hk : 0 < k) (P : Fin k → Process X R Y) (ε δ : Fin k → ℝ)
    (he : ∀ i, 0 ≤ ε i) (hd : ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i (A : RequestStrategy R Y),
      ContinualCounting.IsApproxDP (fun x y => adj x y ∨ adj y x)
        (interLaw (P i) A) (ε i) (δ i))
    (A : RequestStrategy (Fin k × R) Y) (E : ℝ) (hE : 0 ≤ E) :
    ContinualCounting.IsApproxDP (fun x y => adj x y ∨ adj y x)
      (interLaw (concurrent P) A) E (optimalDelta ε δ E) := by sorry

end ExPostPrivacy
