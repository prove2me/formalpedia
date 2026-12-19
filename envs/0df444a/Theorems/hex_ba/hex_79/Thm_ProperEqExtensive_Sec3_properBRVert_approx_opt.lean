-- Prove2me | Theorems.hex_ba.hex_79.Thm_ProperEqExtensive_Sec3_properBRVert_approx_opt
-- name    : ProperEqExtensive.Sec3.properBRVert_approx_opt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:51:36.768993+00:00
-- url     : https://prove2.me/theorems/ba793b1c-831a-5f1b-998e-37aa717143fe
-- title:
--   $\varepsilon$-proper best responses are $O(\varepsilon)$-approximate best responses
-- statement:
--   Let $V\subset\mathbb R^{\kappa}$ be a finite vertex set and $u$ a utility vector. Let $x$ be an $\varepsilon$-proper best response to $u$ in the sense of Definition 3.1, with $\varepsilon\ge0$: $x=\sum_{s\in V}w(s)s$ for a full-support distribution $w$ on $V$ with $w(s)\le\varepsilon w(s')$ whenever $\langle u,s\rangle<\langle u,s'\rangle$. Then for every vertex $s_0\in V$,
--
--   $$\langle u,x\rangle\ \ge\ \langle u,s_0\rangle-\varepsilon\sum_{s\in V}\bigl|\langle u,s_0\rangle-\langle u,s\rangle\bigr| .$$
--
--   In particular, taking $s_0$ to be an optimal vertex shows that an $\varepsilon$-proper best response is an $O(\varepsilon)$-approximate best response. Its utility loss is at most $\varepsilon\,|V|$ times the spread of the utilities over $V$. This quantifies how proper best responses approach exact best responses as $\varepsilon\to0$, which is the mechanism behind passing from $\varepsilon$-proper equilibria to proper equilibria (Sections 2 and 3).
--
--   **Formalization Note** $\langle u,s\rangle$ is `ip u s`, and the hypothesis is `IsEpsProperBRVert V u ε x`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 3.1, p. 7 (PDF p. 9); approximation of best responses by eps-proper best responses (Sections 2-3).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem properBRVert_approx_opt {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) (s₀ : κ → ℝ) (hs₀ : s₀ ∈ V) :
    ip u s₀ - ε * ∑ s ∈ V, |ip u s₀ - ip u s| ≤ ip u x := by sorry

end ProperEqExtensive.Sec3
