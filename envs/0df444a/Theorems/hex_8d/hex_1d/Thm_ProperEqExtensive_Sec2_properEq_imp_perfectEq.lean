-- Prove2me | Theorems.hex_8d.hex_1d.Thm_ProperEqExtensive_Sec2_properEq_imp_perfectEq
-- name    : ProperEqExtensive.Sec2.properEq_imp_perfectEq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:58:03.864224+00:00
-- url     : https://prove2.me/theorems/8d1d4c80-bb58-51eb-a8c6-9b36f9703c02
-- title:
--   Every proper equilibrium is a perfect equilibrium
-- statement:
--   Let $G$ be a finite normal-form game with player set $\iota$, finite pure-strategy sets $S_i$ and utilities $u_i$. Then every (normal-form) proper equilibrium of $G$ is a perfect equilibrium of $G$:
--
--   $$\pi^\ast \text{ is a limit of } \varepsilon^{(t)}\text{-proper equilibria} \;\Longrightarrow\; \pi^\ast \text{ is a limit of } \varepsilon^{(t)}\text{-perfect equilibria}.$$
--
--   The key step is the observation after Definition 2.4 of the paper that every $\varepsilon$-proper best response is an $\varepsilon$-perfect best response. If $\pi_i$ is fully mixed and a pure strategy $a$ is strictly worse than $a'$ against $\pi_{-i}$, then $\pi_i(a)\le\varepsilon\,\pi_i(a')\le\varepsilon$, because $\pi_i(a')\le 1$. Hence the same sequences $\pi^{(t)}\to\pi^\ast$ and $\varepsilon^{(t)}\to0$ that witness properness also witness perfection.
--
--   This places proper equilibrium as a refinement of perfect equilibrium, which is the hierarchy (Nash $\supseteq$ perfect $\supseteq$ proper) that motivates the paper.
--
--   **Formalization Note** Perfect and proper equilibria are `NFGame.IsPerfectEq` and `NFGame.IsProperEq` from `Def_ProperEqExtensive_Game`: limits along sequences with $\varepsilon^{(t)}>0$, $\varepsilon^{(t)}\to0$. Definition 2.4 is used with the corrected direction of Definition 3.1. No sign or size condition on $\varepsilon$ is needed in the best-response implication.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2, p. 4 (PDF p. 7), remark after Definition 2.4: 'Obviously, every ε-proper best response is ε-perfect, but not vice-versa'; Definition 2.5.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive NFGame

theorem properEq_imp_perfectEq {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsProperEq πs) : G.IsPerfectEq πs := by sorry

end ProperEqExtensive.Sec2
