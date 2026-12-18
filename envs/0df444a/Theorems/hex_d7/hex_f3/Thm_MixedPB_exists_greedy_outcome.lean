-- Prove2me | Theorems.hex_d7.hex_f3.Thm_MixedPB_exists_greedy_outcome
-- name    : MixedPB.exists_greedy_outcome
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:22:43.757162+00:00
-- url     : https://prove2.me/theorems/d7f305e7-fff1-5b6f-872e-00f86c4c29bc
-- title:
--   Greedy is well defined: a Greedy outcome always exists
-- statement:
--   **Greedy always produces an outcome.**
--
--   For every instance, budget $B_G$ and starting set $P_0$, the standard Greedy rule has a terminating run: there is an outcome $P^*$. Greedy repeatedly adds an affordable project with the largest number of supporters, and stops when no unselected project is affordable.
--
--   Mixed rules start with Greedy as $R_1$, so this result ensures that the hypotheses of Theorem 3, Proposition 8 and related results can be met for every instance.
-- source:
--   arXiv:2606.23320v2, Section 2 (Greedy, PDF p. 3)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

/-- Greedy is well defined: from every starting set and for every budget, the standard
Greedy rule has a terminating run. -/
theorem exists_greedy_outcome {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P) :
    ∃ Pstar, IsGreedyOutcome I .standard B_G P₀ Pstar := by sorry

end MixedPB
