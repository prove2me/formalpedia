-- Prove2me | Theorems.hex_bb.hex_b0.Thm_ProperEqExtensive_Sec2_epsEq_mono
-- name    : ProperEqExtensive.Sec2.epsEq_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:07:48.119418+00:00
-- url     : https://prove2.me/theorems/bbb075c2-1bb8-5bd6-a215-80263fa59e30
-- title:
--   $\varepsilon$-proper and $\varepsilon$-perfect equilibria are monotone in $\varepsilon$
-- statement:
--   Let $G$ be a finite normal-form game, $\pi$ a profile, and $\varepsilon\le\varepsilon'$. Then:
--
--   1. if $\pi$ is an $\varepsilon$-proper equilibrium (Definition 2.5), it is an $\varepsilon'$-proper equilibrium;
--   2. if $\pi$ is an $\varepsilon$-perfect equilibrium (Definition 2.5), it is an $\varepsilon'$-perfect equilibrium.
--
--   Recall that $\pi_i$ is an $\varepsilon$-proper best response if it is fully mixed and $u_i(a,\pi_{-i})<u_i(b,\pi_{-i})$ implies $\pi_i(a)\le\varepsilon\pi_i(b)$. It is an $\varepsilon$-perfect best response if, under the same hypothesis, $\pi_i(a)\le\varepsilon$.
--
--   Both approximate notions become weaker as $\varepsilon$ grows. In particular, the defining sequences of proper and perfect equilibria may be taken with any $\varepsilon^{(t)}$ that dominate the given ones.
--
--   **Formalization Note** The notions are `NFGame.IsEpsProperEq` and `NFGame.IsEpsPerfectEq`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.3-2.5, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem epsEq_mono {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε ε' : ℝ) (hεε' : ε ≤ ε') (π : ∀ j, S j → ℝ) :
    (G.IsEpsProperEq ε π → G.IsEpsProperEq ε' π) ∧
      (G.IsEpsPerfectEq ε π → G.IsEpsPerfectEq ε' π) := by sorry

end ProperEqExtensive.Sec2
