-- Prove2me | Theorems.hex_9e.hex_8c.Thm_ProperEqExtensive_Sec2_properEqPoint_closed
-- name    : ProperEqExtensive.Sec2.properEqPoint_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:35:01.081371+00:00
-- url     : https://prove2.me/theorems/9e8c00a9-f4c2-5ec3-8bce-9d9fbaeb981a
-- title:
--   The set of normal-form proper equilibrium points of a polytope game is closed
-- statement:
--   Let $X=\prod_iX_i$ be a game given by finite vertex sets $V_i$, with $X_i=\operatorname{conv}V_i$ (Section 2.1). A profile of points $x$ is a normal-form proper equilibrium if $x_i=\mathbb E_{s\sim\pi_i}[s]$ for every player $i$, where $\pi$ is a proper equilibrium of the represented normal-form game, whose pure strategies are the vertices.
--
--   The set of such points is closed: if every $x^{(k)}$ is a normal-form proper equilibrium point and $x^{(k)}\to x$, then $x$ is one as well,
--
--   $$x^{(k)}\in\mathrm{PE}_{\mathrm{pt}}(X)\ \ \forall k,\qquad x^{(k)}\to x\quad\Longrightarrow\quad x\in\mathrm{PE}_{\mathrm{pt}}(X).$$
--
--   The computational problems of Section 2.2.2 ask for points within Euclidean distance $\delta$ of this set, and of its extensive-form version. Closedness ensures that "distance to the set of normal-form proper equilibria" is attained and that exact solutions are limits of approximate ones.
--
--   **Formalization Note** The notion is `VGame.IsProperEqPoint`. The representing proper equilibria need not converge, but a subsequence of them does.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, pp. 4-5 (PDF pp. 6-7): normal-form proper equilibria of polytope games as expected points; Definition 2.5; Section 2.2.2.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properEqPoint_closed {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (G : VGame ι κ) (xk : ℕ → ∀ i, κ i → ℝ) (x : ∀ i, κ i → ℝ)
    (hk : ∀ k, G.IsProperEqPoint (xk k)) (hlim : Tendsto xk atTop (𝓝 x)) :
    G.IsProperEqPoint x := by sorry

end ProperEqExtensive.Sec2
