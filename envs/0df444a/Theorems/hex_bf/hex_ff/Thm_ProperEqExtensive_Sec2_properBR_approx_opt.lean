-- Prove2me | Theorems.hex_bf.hex_ff.Thm_ProperEqExtensive_Sec2_properBR_approx_opt
-- name    : ProperEqExtensive.Sec2.properBR_approx_opt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:02:26.148489+00:00
-- url     : https://prove2.me/theorems/bfffc2a0-4b88-5074-b9b5-647c31840ce8
-- title:
--   Normal-form $\varepsilon$-proper best responses are $O(\varepsilon)$-approximate best responses
-- statement:
--   Let $G$ be a finite normal-form game, $i$ a player with pure strategies $S_i$, and $\pi$ a profile of mixed strategies. Write $u_i(\pi)$ for player $i$'s expected utility and $u_i(a,\pi_{-i})$ for the utility of deviating to the pure strategy $a\in S_i$. Suppose $\pi_i$ is an $\varepsilon$-proper best response with $\varepsilon\ge0$ (Definition 2.4): $\pi_i$ is fully mixed, and $u_i(a,\pi_{-i})<u_i(a',\pi_{-i})$ implies $\pi_i(a)\le\varepsilon\,\pi_i(a')$. Then for every pure strategy $a_0\in S_i$,
--
--   $$u_i(\pi)\ \ge\ u_i(a_0,\pi_{-i})-\varepsilon\sum_{a\in S_i}\bigl|u_i(a_0,\pi_{-i})-u_i(a,\pi_{-i})\bigr| .$$
--
--   Taking $a_0$ to be a best pure response shows that an $\varepsilon$-proper best response is an $O(\varepsilon)$-approximate best response. This is the quantitative reason why limits of $\varepsilon$-proper equilibria, the proper equilibria of Definition 2.5, are Nash equilibria. It is the normal-form counterpart of the polytope statement for Definition 3.1.
--
--   **Formalization Note** $u_i(\pi)$ is `NFGame.expUtil` and $u_i(a,\pi_{-i})$ is `NFGame.devUtil`. The hypothesis is `NFGame.IsEpsProperBR ε i π`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.4-2.5, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properBR_approx_opt {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (hε : 0 ≤ ε) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsProperBR ε i π) (a₀ : S i) :
    G.devUtil i a₀ π - ε * ∑ a, |G.devUtil i a₀ π - G.devUtil i a π| ≤ G.expUtil i π := by sorry

end ProperEqExtensive.Sec2
