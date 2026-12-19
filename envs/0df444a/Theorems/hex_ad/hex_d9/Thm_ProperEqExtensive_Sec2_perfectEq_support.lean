-- Prove2me | Theorems.hex_ad.hex_d9.Thm_ProperEqExtensive_Sec2_perfectEq_support
-- name    : ProperEqExtensive.Sec2.perfectEq_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:47:31.670655+00:00
-- url     : https://prove2.me/theorems/add95ac7-63eb-523f-8553-1a9808d3a3c9
-- title:
--   Perfect equilibria put no mass on strictly worse pure strategies
-- statement:
--   Let $G$ be a finite normal-form game and let $\pi^\ast$ be a perfect equilibrium (Definition 2.5): a limit of $\varepsilon^{(t)}$-perfect equilibria $\pi^{(t)}$ with $\varepsilon^{(t)}>0$ and $\varepsilon^{(t)}\to0$. Here an $\varepsilon$-perfect best response (Definition 2.3) is fully mixed and gives probability at most $\varepsilon$ to every pure strategy that is strictly worse than another one. Then
--
--   $$u_i(a,\pi^\ast_{-i})<u_i(b,\pi^\ast_{-i})\ \Longrightarrow\ \pi^\ast_i(a)=0 .$$
--
--   So a perfect equilibrium plays only pure best responses, which is the support form of the inclusion of perfect equilibria among Nash equilibria. Together with the corresponding statement for proper equilibria, it gives the support part of the chain of refinements, proper $\subseteq$ perfect $\subseteq$ Nash, recalled in Section 2.
--
--   **Formalization Note** The hypothesis is `NFGame.IsPerfectEq`, and $u_i(a,\pi_{-i})$ is `NFGame.devUtil i a π`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.3 and 2.5, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectEq_support {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsPerfectEq πs) (i : ι) (a b : S i)
    (hlt : G.devUtil i a πs < G.devUtil i b πs) : πs i a = 0 := by sorry

end ProperEqExtensive.Sec2
