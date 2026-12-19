-- Prove2me | Theorems.hex_c9.hex_e3.Thm_ProperEqExtensive_Sec3_properBRVert_strict_order
-- name    : ProperEqExtensive.Sec3.properBRVert_strict_order
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:54:38.653424+00:00
-- url     : https://prove2.me/theorems/c9e38b47-ee48-519e-90a4-41edf2ec55f2
-- title:
--   For $\varepsilon<1$, Def. 3.1 weights are strictly payoff-monotone and their mode is optimal
-- statement:
--   Let $V\subset\mathbb R^{\kappa}$ be a finite vertex set, $u$ a utility vector, and $x$ an $\varepsilon$-proper best response to $u$ in the sense of Definition 3.1, with $\varepsilon<1$. Then there is a full-support distribution $w$ on $V$ with $x=\sum_{s\in V}w(s)\,s$ such that:
--
--   1. $w$ strictly respects the payoff order: $\langle u,s\rangle<\langle u,s'\rangle\ \Longrightarrow\ w(s)<w(s')$;
--   2. every vertex of maximal weight is an optimal vertex: if $w(s')\le w(s)$ for all $s'\in V$, then $\langle u,s'\rangle\le\langle u,s\rangle$ for all $s'\in V$.
--
--   For $\varepsilon<1$, the weights of a proper best response are therefore an order-preserving encoding of the payoffs. Their mode is an exact best response, so an $\varepsilon$-proper best response always reveals an optimal vertex of $X=\operatorname{conv}V$.
--
--   **Formalization Note** The hypothesis is `IsEpsProperBRVert V u ε x`, and $\langle u,s\rangle$ is `ip u s`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 3.1, p. 7 (PDF p. 9).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem properBRVert_strict_order {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε : ℝ)
    (hε : ε < 1) (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) :
    ∃ w : (κ → ℝ) → ℝ, (∀ s ∈ V, 0 < w s) ∧ ∑ s ∈ V, w s = 1 ∧ x = ∑ s ∈ V, w s • s ∧
      (∀ s ∈ V, ∀ s' ∈ V, ip u s < ip u s' → w s < w s') ∧
      (∀ s ∈ V, (∀ s' ∈ V, w s' ≤ w s) → ∀ s' ∈ V, ip u s' ≤ ip u s) := by sorry

end ProperEqExtensive.Sec3
