-- Prove2me | Theorems.hex_7a.hex_a2.Thm_ProperEqExtensive_Sec2_perfectBR_not_properBR
-- name    : ProperEqExtensive.Sec2.perfectBR_not_properBR
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:12:11.255169+00:00
-- url     : https://prove2.me/theorems/7aa2f264-d44a-50f9-a863-283ab9b03354
-- title:
--   An $\varepsilon$-perfect best response need not be $\varepsilon$-proper
-- statement:
--   For every $\varepsilon$ with $0<\varepsilon<1$ there is a finite normal-form game and a strategy that is an $\varepsilon$-perfect best response but not an $\varepsilon$-proper best response:
--
--   $$\exists\,G,\pi:\quad \pi_1\ \text{is } \varepsilon\text{-perfect against } \pi_{-1}\quad\text{and}\quad \pi_1\ \text{is not } \varepsilon\text{-proper against } \pi_{-1}.$$
--
--   Here (Definitions 2.3 and 2.4 of the paper) $\pi_i$ is an $\varepsilon$-perfect best response if it is fully mixed and every strictly suboptimal pure strategy has probability at most $\varepsilon$. It is an $\varepsilon$-proper best response if it is fully mixed and whenever $u_i(a,\pi_{-i})<u_i(a',\pi_{-i})$ we have $\pi_i(a)\le\varepsilon\,\pi_i(a')$.
--
--   This is the "but not vice-versa" half of the paper's remark after Definition 2.4: properness is strictly more demanding than perfection, even for single-player decision problems. It is because properness controls the relative weights of all suboptimal strategies that $\varepsilon$-proper best responses can need doubly exponentially small probabilities (Section 3).
--
--   **Formalization Note** The game is stated existentially, with one player (indexed by `Unit`) and a pure-strategy family `S : Unit → Type` with a `Fintype` instance.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2, p. 4 (PDF p. 7), remark after Definition 2.4: 'every ε-proper best response is ε-perfect, but not vice-versa'.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive NFGame

theorem perfectBR_not_properBR (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (S : Unit → Type) (_ : ∀ i, Fintype (S i)) (G : NFGame Unit S) (π : ∀ j, S j → ℝ),
      G.IsEpsPerfectBR ε () π ∧ ¬ G.IsEpsProperBR ε () π := by sorry

end ProperEqExtensive.Sec2
