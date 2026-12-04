-- Prove2me | Theorems.hex_71.hex_3d.Thm_NearlyOptimalListLabeling_corollary6
-- name    : NearlyOptimalListLabeling.corollary6
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T21:59:05.835847+00:00
-- url     : https://prove2.me/theorems/713d50fe-b147-566c-bbb7-8d958ae70460
-- title:
--   Corollary 6 — validity of See-Saw placements
-- statement:
--   For all outcomes of the algorithmic choices with positive probability, each prefix layout of See-Saw contains precisely its present keys in strictly increasing slots in the physical array. The charged work also upper bounds the edit and the number of surviving keys whose slots change.
--
--   The statement uses a leaf procedure satisfying the classical placement interface. The input keys are fixed before sampling.
--
--   **Formalization note.** The execution uses fixed distinct keys, sufficient size, explicit positive tuning with $a\ge100b$, and a valid leaf procedure. The validity assertion includes the initial placement and domination of the physical relabel charge by the recorded work, making the connection between placement and cost explicit.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §5.1, p. 9. https://arxiv.org/pdf/2405.00807v1#page=10

import Definitions.hex_c2.hex_01.Def_NearlyOptimalListLabeling_Execution

namespace NearlyOptimalListLabeling

theorem corollary6 (a b : ℝ) (hb : 0 < b) (hab : 100 * b ≤ a)
    (leaf : LeafRule) (hvalid : leaf.valid) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (initial inserts : List ℕ),
      Execution.AdmissibleInput m initial inserts →
      ∀ run ∈ (Execution.law ⟨m / 2, a, b⟩ leaf m initial inserts).support,
        run.Correct m initial inserts := by sorry

end NearlyOptimalListLabeling
