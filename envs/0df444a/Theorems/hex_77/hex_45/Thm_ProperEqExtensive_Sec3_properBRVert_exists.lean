-- Prove2me | Theorems.hex_77.hex_45.Thm_ProperEqExtensive_Sec3_properBRVert_exists
-- name    : ProperEqExtensive.Sec3.properBRVert_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:07:36.597492+00:00
-- url     : https://prove2.me/theorems/77457cf5-e26b-5ebb-8ade-b5d9af1cded8
-- title:
--   $\varepsilon$-proper best responses (Def. 3.1) exist for every $\varepsilon>0$
-- statement:
--   Let $V\subset\mathbb R^{\kappa}$ be a nonempty finite vertex set, $u$ a utility vector, and $\varepsilon>0$. Then an $\varepsilon$-proper best response to $u$ in the sense of Definition 3.1 exists. That is, there are a point $x$ and a full-support distribution $w$ on $V$ with
--
--   $$x=\sum_{s\in V}w(s)\,s,\qquad\langle u,s\rangle<\langle u,s'\rangle\ \Longrightarrow\ w(s)\le\varepsilon\,w(s').$$
--
--   The construction uses levels. Rank the distinct values $\langle u,s\rangle$, $s\in V$, from the top, and let $\ell(s)$ be the number of values strictly above $\langle u,s\rangle$. Then put weight proportional to $\delta^{\ell(s)}$ on $s$, where $\delta=\min(\varepsilon,1)$. This is the polytope-game version of the standard construction of $\varepsilon$-proper responses, which underlies the existence of proper equilibria and the level construction used in Section 4 for LP (4).
--
--   **Formalization Note** The notion is `IsEpsProperBRVert V u ε x`, and nonemptiness of $V$ is `V.Nonempty`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 3.1, p. 7 (PDF p. 9).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem properBRVert_exists {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (hV : V.Nonempty)
    (u : κ → ℝ) (ε : ℝ) (hε : 0 < ε) : ∃ x, IsEpsProperBRVert V u ε x := by sorry

end ProperEqExtensive.Sec3
