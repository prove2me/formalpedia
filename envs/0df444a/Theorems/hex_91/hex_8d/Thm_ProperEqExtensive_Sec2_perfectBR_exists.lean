-- Prove2me | Theorems.hex_91.hex_8d.Thm_ProperEqExtensive_Sec2_perfectBR_exists
-- name    : ProperEqExtensive.Sec2.perfectBR_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:46:26.563008+00:00
-- url     : https://prove2.me/theorems/918d9619-3134-57ba-9f9c-31cd218144b6
-- title:
--   Existence of $\varepsilon$-perfect best responses
-- statement:
--   Let $G$ be a finite normal-form game, $i$ a player with a nonempty set $S_i$ of pure strategies, $\pi$ any profile, and $\varepsilon>0$. Then player $i$ has an $\varepsilon$-perfect best response to $\pi_{-i}$ (Definition 2.3): there is a mixed strategy $p$ on $S_i$ such that, in the profile $(p,\pi_{-i})$,
--
--   $$p \text{ is fully mixed, and } p(a)\le\varepsilon \text{ whenever } u_i(a,\pi_{-i})<u_i(b,\pi_{-i}) \text{ for some } b\in S_i .$$
--
--   This is the existence step behind the existence of $\varepsilon$-perfect equilibria (Definition 2.5): the $\varepsilon$-perfect best-response correspondence has nonempty values, so a fixed-point argument applies.
--
--   **Formalization Note** The modified profile is `Function.update π i p`, and the conclusion is `NFGame.IsEpsPerfectBR ε i (Function.update π i p)`. Because $u_i(a,\pi_{-i})$ does not depend on $\pi_i$, the suboptimality test is the same before and after the update.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.3 and 2.5, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectBR_exists {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (i : ι) [Nonempty (S i)] (π : ∀ j, S j → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : S i → ℝ, G.IsEpsPerfectBR ε i (Function.update π i p) := by sorry

end ProperEqExtensive.Sec2
