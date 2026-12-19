-- Prove2me | Theorems.hex_87.hex_e7.Thm_ProperEqExtensive_Sec2_perfectBR_approx_opt
-- name    : ProperEqExtensive.Sec2.perfectBR_approx_opt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:40:47.385537+00:00
-- url     : https://prove2.me/theorems/87e79924-ec36-5290-8f09-1a4dbbf6a15d
-- title:
--   $\varepsilon$-perfect best responses are $O(\varepsilon)$-approximate best responses
-- statement:
--   Let $G$ be a finite normal-form game, $i$ a player, and $\pi$ a profile in which $\pi_i$ is an $\varepsilon$-perfect best response with $\varepsilon\ge0$ (Definition 2.3): $\pi_i$ is fully mixed, and $\pi_i(a)\le\varepsilon$ whenever some $b$ has $u_i(a,\pi_{-i})<u_i(b,\pi_{-i})$. Then for every pure strategy $a_0\in S_i$,
--
--   $$u_i(\pi)\ \ge\ u_i(a_0,\pi_{-i})-\varepsilon\sum_{a\in S_i}\bigl|u_i(a_0,\pi_{-i})-u_i(a,\pi_{-i})\bigr| .$$
--
--   Taking $a_0$ to be a best pure response shows that an $\varepsilon$-perfect best response is an $O(\varepsilon)$-approximate best response. This is the quantitative content of "perfect equilibria are Nash equilibria". It is the trembling-hand analogue of the corresponding bound for $\varepsilon$-proper best responses (Definition 2.4).
--
--   **Formalization Note** $u_i(\pi)$ is `NFGame.expUtil` and $u_i(a,\pi_{-i})$ is `NFGame.devUtil`. The hypothesis is `NFGame.IsEpsPerfectBR ε i π`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.3 and 2.5, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectBR_approx_opt {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (hε : 0 ≤ ε) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsPerfectBR ε i π) (a₀ : S i) :
    G.devUtil i a₀ π - ε * ∑ a, |G.devUtil i a₀ π - G.devUtil i a π| ≤ G.expUtil i π := by sorry

end ProperEqExtensive.Sec2
