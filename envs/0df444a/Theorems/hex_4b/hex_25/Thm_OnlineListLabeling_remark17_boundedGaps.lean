-- Prove2me | Theorems.hex_4b.hex_25.Thm_OnlineListLabeling_remark17_boundedGaps
-- name    : OnlineListLabeling.remark17_boundedGaps
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T19:38:34.167559+00:00
-- url     : https://prove2.me/theorems/4b25057d-e0db-53be-b2b7-e05da6faa2f0
-- title:
--   Remark 17 — constant gaps at constant load
-- statement:
--   In the Zeno embedding and its shifted version, at a load bounded below by a positive constant, consecutive elements are at a bounded slot distance. The bound is deterministic and may depend on the lower bound on the load.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 15, Remark 17. https://arxiv.org/pdf/2203.02763v3#page=16

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

namespace OnlineListLabeling

theorem remark17_boundedGaps :
    ∀ K : ℝ, 1 ≤ K → ∃ G n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m n : ℕ) (ε : ℝ), n₀ ≤ n → 0 < ε → ε < 1 →
        (1 + ε) * ((n + 1 : ℕ) : ℝ) ≤ m → (m : ℝ) ≤ K * (n : ℝ) →
          ∀ (r : Fin (n + 1)) (p : LayoutPair n),
            p ∈ (zenoLaw m n ε r).support ∨ p ∈ (shiftedZenoLaw m n ε r).support →
              BoundedGaps G p.1 ∧ BoundedGaps G p.2 := by sorry

end OnlineListLabeling
