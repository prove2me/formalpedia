-- Prove2me | Theorems.hex_d3.hex_83.Thm_OnlineListLabeling_corollary15_linearBound
-- name    : OnlineListLabeling.corollary15_linearBound
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:37:49.028899+00:00
-- url     : https://prove2.me/theorems/d383e4d1-5523-5702-8622-f48ad4f3c757
-- title:
--   Corollary 15 — linear-space upper bound
-- statement:
--   For an array in the regime $m=n(1+\Theta(1))$, there is a randomized online list-labeling algorithm with expected relabeling cost $O(\log^{3/2}n)$ for each legal insertion or deletion. This is a per-edit guarantee after any fixed legal sequence from an empty array. For a given edit, the two occupancy endpoints differ by one, and the density bounds and logarithm use the larger occupancy.
--
--   **Proof witness.** The paper uses the shifted Zeno embedding. History independence and insertion/deletion symmetry are properties of that construction and supply its layout laws for the cost analysis.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 14, Corollary 15. https://arxiv.org/pdf/2203.02763v3#page=15

import Definitions.hex_46.hex_bf.Def_OnlineListLabeling_OnlineCost
open scoped ENNReal

namespace OnlineListLabeling

theorem corollary15_linearBound :
    ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ m : ℕ, ∃ A : Policy (Layout m) (denseCeiling m a),
        ∀ (before after : ℕ) (trace : Trace (denseCeiling m a) 0 before)
          (edit : Edit (denseCeiling m a) before after),
          n₀ ≤ max before after → (m : ℝ) ≤ (1 + b) * ((max before after : ℕ) : ℝ) →
            let current := (A.run relabelCharge A.initial trace).map Prod.fst
            let costs := current.bind fun state =>
              (A.update edit state).map fun next =>
                relabelCharge edit (A.layout state) (A.layout next)
            (∑' moved : ℕ, costs moved * (moved : ℝ≥0∞)) ≤
              ENNReal.ofReal (C * logThreeHalves (max before after)) := by sorry

end OnlineListLabeling
