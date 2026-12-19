-- Prove2me | Theorems.hex_67.hex_3d.Thm_AlpogePlane_even_graph_obstruction
-- name    : AlpogePlane.even_graph_obstruction
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T16:04:20.909292+00:00
-- url     : https://prove2.me/theorems/673d819f-9c44-5e36-8150-048f84c02319
-- title:
--   A necessary slope for even graph slices through the three Alpöge collision points
-- statement:
--   Let $F$ be the three-dimensional Alpöge map, let $g(x)=h(x^2)$ be an even complex polynomial with $g(0)=-1/4$ and $g(1)=13/2$, and let $P,Q$ be arbitrary complex polynomials in three variables. Consider the plane map
--   $$(x,y)\longmapsto(P(F(x,y,g(x))),Q(F(x,y,g(x)))).$$
--   1. If its Jacobian determinant is a nonzero constant, then $g'(1)=-27/2$.
--   2. For $g(x)=-1/4+ax^2+bx^4$, this forces $a=81/4$ and $b=-27/2$.
--   3. In particular $g(x)=(27x^2-1)/4$ cannot work.
--
--   These are necessary conditions. No existence assertion is made for the quartic.
-- source:
--   Alpöge map and collision points, https://mathworld.wolfram.com/JacobianConjecture.html, equations (1)–(6). The quadratic obstruction and local row method appear in https://github.com/nasqret/jacobian-counterexample/blob/main/knowledge/plane-descent-obstructions.md under “Arbitrary target polynomials on the collision graph”. Here the graph varies over even polynomials.

import Definitions.hex_8c.hex_3c.Def_AlpogePlane
open AlpogePlane

theorem AlpogePlane.even_graph_obstruction :
    (∀ h p q : AlpogePlane.E, AlpogePlane.E.val (base 0) h = -1/4 → AlpogePlane.E.val (base 1) h = 13/2 →
      Keller (evenGraph h) p q → AlpogePlane.E.D (base 1) ex (evenGraph h) = -27/2) ∧
    (∀ (a b : ℂ) (p q : AlpogePlane.E), AlpogePlane.E.val (base 1) (quartic a b) = 13/2 →
      Keller (quartic a b) p q → a = 81/4 ∧ b = -27/2) ∧
    (∀ p q : AlpogePlane.E, ¬ Keller (quartic (27/4) 0) p q) := by sorry
