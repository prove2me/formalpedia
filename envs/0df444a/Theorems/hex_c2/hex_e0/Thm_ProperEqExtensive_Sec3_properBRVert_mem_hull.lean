-- Prove2me | Theorems.hex_c2.hex_e0.Thm_ProperEqExtensive_Sec3_properBRVert_mem_hull
-- name    : ProperEqExtensive.Sec3.properBRVert_mem_hull
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:41:14.213772+00:00
-- url     : https://prove2.me/theorems/c2e0bd79-d4c1-5414-bca8-e69d608be74b
-- title:
--   $\varepsilon$-proper best responses (Def. 3.1) are feasible and monotone in $\varepsilon$
-- statement:
--   Let $V\subset\mathbb R^{\kappa}$ be a finite vertex set, $X=\operatorname{conv}V$, and $u$ a utility vector. Following Definition 3.1, a point $x$ is an $\varepsilon$-proper best response to $u$ when
--
--   $$x=\sum_{s\in V}w(s)\,s$$
--
--   for a full-support probability distribution $w$ on $V$ such that $\langle u,s\rangle<\langle u,s'\rangle$ implies $w(s)\le\varepsilon\,w(s')$.
--
--   If $x$ is an $\varepsilon$-proper best response and $\varepsilon\le\varepsilon'$, then:
--
--   1. $x\in\operatorname{conv}V=X$, so $x$ is a feasible strategy;
--   2. $x$ is also an $\varepsilon'$-proper best response, so the notion is monotone in $\varepsilon$.
--
--   These are the basic properties of Definition 3.1 used throughout Section 3. Proper best responses are points of the polytope, and constructions that produce an $\varepsilon$-proper best response for a smaller $\varepsilon$ also provide it for every larger one.
--
--   **Formalization Note** The notion is `IsEpsProperBRVert V u ε x`. The distribution $w$ is a real function that is positive on $V$ and sums to $1$ over $V$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 3.1, p. 7 (PDF p. 9).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem properBRVert_mem_hull {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε ε' : ℝ)
    (hεε' : ε ≤ ε') (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) :
    x ∈ convexHull ℝ (V : Set (κ → ℝ)) ∧ IsEpsProperBRVert V u ε' x := by sorry

end ProperEqExtensive.Sec3
