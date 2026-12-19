-- Prove2me | Theorems.hex_d9.hex_a6.Thm_ProperEqExtensive_Christmas_qpe_not_proper
-- name    : ProperEqExtensive.Christmas.qpe_not_proper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:22:21.603606+00:00
-- url     : https://prove2.me/theorems/d9a6570c-3b8d-5bab-a918-198cec012e8b
-- title:
--   Christmas game: a quasi-perfect equilibrium that is not normal-form proper
-- statement:
--   In the "matching pennies on Christmas day" game of Miltersen and Sørensen (Figure 2), there is a quasi-perfect equilibrium that is not a normal-form proper equilibrium.
--
--   Player 1 picks Heads or Tails and then chooses whether to give player 2 a gift of $1. Player 2 observes only whether the gift was given and then guesses Heads or Tails. In this zero-sum game, player 2 receives $2 (correct guess, gift), $1 (correct, no gift), $1 (wrong, gift) or $0 (wrong, no gift).
--
--   Let $x$ be the profile in which:
--   1. player 1 plays Heads and Tails with probability $\tfrac12$ each and never gives the gift;
--   2. player 2 plays Heads and Tails with probability $\tfrac12$ each after observing NoGift, and Heads with probability $1$ after observing Gift.
--
--   Then $x$ is a quasi-perfect equilibrium of the game, but $x$ is not a normal-form proper equilibrium.
--
--   Appendix A of the source uses this example to show that normal-form proper equilibria are a strict refinement of quasi-perfect equilibria: the unique normal-form proper equilibrium has player 2 mixing $\tfrac12$–$\tfrac12$ after the (off-path) gift.
--
--   **Formalization Note** Sequence-form vectors: player 1's sequences are $(\varnothing,H,T,H\cdot\mathrm{Gift},H\cdot\mathrm{NoGift},T\cdot\mathrm{Gift},T\cdot\mathrm{NoGift})$, and player 2's are $(\varnothing,(\mathrm{Gift},H),(\mathrm{Gift},T),(\mathrm{NoGift},H),(\mathrm{NoGift},T))$. The profile is therefore $x_1=(1,\tfrac12,\tfrac12,0,\tfrac12,0,\tfrac12)$ and $x_2=(1,1,0,\tfrac12,\tfrac12)$. Quasi-perfection is the sequence-form definition `EFG.IsQuasiPerfectEq` of the platform definition `ProperEqExtensive_QPE`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix A, p. 19 (PDF p. 21), Figure 2; Miltersen and Sørensen (2008).

import Mathlib
import Definitions.hex_62.hex_be.Def_ProperEqExtensive_Christmas
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE

namespace ProperEqExtensive.Christmas

open ProperEqExtensive

theorem qpe_not_proper (x : game.Profile) (h0 : x 0 = ![1, 1 / 2, 1 / 2, 0, 1 / 2, 0, 1 / 2])
    (h1 : x 1 = ![1, 1, 0, 1 / 2, 1 / 2]) :
    game.IsQuasiPerfectEq x ∧ ¬ game.IsNFProperEqPoint x := by sorry

end ProperEqExtensive.Christmas
