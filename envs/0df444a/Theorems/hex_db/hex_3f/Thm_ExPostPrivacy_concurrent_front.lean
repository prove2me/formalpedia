-- Prove2me | Theorems.hex_db.hex_3f.Thm_ExPostPrivacy_concurrent_front
-- name    : ExPostPrivacy.concurrent_front
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:30:58.740845+00:00
-- url     : https://prove2.me/theorems/db3f86f6-3b73-5d44-87d3-5d753a81bb99
-- title:
--   Optimal composition of a bounded number of addressed requests
-- statement:
--   At a fixed horizon $m$, assume each system is individually private in both directions for every stand-alone strategy observed through $m$ rounds. An adaptive dispatcher making $m$ requests in total satisfies the optimal subset-sum composition bound for its entire finite transcript. Messages may range over standard Borel spaces.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 1 and Definitions 2.6–2.7, p. 5. Lyu, https://arxiv.org/pdf/2207.09397#page=2 and Murtagh and Vadhan, Theorem 1.5, https://arxiv.org/pdf/1507.03113#page=3. Supporting result for the textbook formulation.

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters
import Definitions.hex_17.hex_b4.Def_ExPostPrivacy_Concurrent

open PrivInfoHier.Main MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ExPostPrivacy

theorem concurrent_front {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    {k : ℕ} (hk : 0 < k) (P : Fin k → Process X R Y) (ε δ : Fin k → ℝ)
    (he : ∀ i, 0 ≤ ε i) (hd : ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (hp : ∀ i (A : RequestStrategy R Y),
      ContinualCounting.IsApproxDP (fun x y => adj x y ∨ adj y x)
        (front (P i) A m) (ε i) (δ i))
    (A : RequestStrategy (Fin k × R) Y) (E : ℝ) (hE : 0 ≤ E) :
    ContinualCounting.IsApproxDP (fun x y => adj x y ∨ adj y x)
      (front (concurrent P) A m) E (optimalDelta ε δ E) := by sorry

end ExPostPrivacy
