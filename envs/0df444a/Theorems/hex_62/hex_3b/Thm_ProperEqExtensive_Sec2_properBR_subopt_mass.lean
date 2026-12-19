-- Prove2me | Theorems.hex_62.hex_3b.Thm_ProperEqExtensive_Sec2_properBR_subopt_mass
-- name    : ProperEqExtensive.Sec2.properBR_subopt_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:12:23.575811+00:00
-- url     : https://prove2.me/theorems/623bd3f0-f259-5d34-b1fa-4b5fefd6d763
-- title:
--   Normal-form $\varepsilon$-proper best responses put mass $\le\varepsilon|S_i|$ on suboptimal strategies
-- statement:
--   Let $G$ be a finite normal-form game, $i$ a player with pure strategies $S_i$, $\varepsilon\ge0$, and $\pi$ a profile in which $\pi_i$ is an $\varepsilon$-proper best response (Definition 2.4). Call $a\in S_i$ *suboptimal* against $\pi_{-i}$ if some $b\in S_i$ has $u_i(a,\pi_{-i})<u_i(b,\pi_{-i})$. Then
--
--   $$\sum_{a\in S_i\ \text{suboptimal}}\pi_i(a)\ \le\ \varepsilon\,|S_i| .$$
--
--   So an $\varepsilon$-proper best response puts all but $O(\varepsilon)$ of its probability on pure best responses. This is the normal-form counterpart of the polytope estimate for Definition 3.1, and the basic reason why proper equilibria are Nash equilibria.
--
--   **Formalization Note** $u_i(a,\pi_{-i})$ is `NFGame.devUtil i a π`, and the hypothesis is `NFGame.IsEpsProperBR ε i π`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 2.4, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properBR_subopt_mass {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (hε : 0 ≤ ε) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsProperBR ε i π) :
    ∑ a ∈ Finset.univ.filter (fun a => ∃ b, G.devUtil i a π < G.devUtil i b π), π i a ≤
      ε * Fintype.card (S i) := by sorry

end ProperEqExtensive.Sec2
