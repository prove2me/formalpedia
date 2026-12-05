-- Prove2me | Theorems.hex_77.hex_23.Thm_WeilConjectures_Etale_dominatedExchange_const
-- name    : WeilConjectures.Etale.dominatedExchange_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:23:01.894953+00:00
-- url     : https://prove2.me/theorems/772354bc-1a54-5a6a-9c1a-d91a829659c6
-- title:
--   On constant coefficients, the exchange of the dominated square is the normalized refinement map
-- statement:
--   Let $u:X\to W$, $k:X\to Q$ be open immersions and $a:W\to Q$ with $u$, $k$, $a$ forming a cartesian square over $1_X$, and $A$ an abelian group. Then the exchange $k_!A_X\to a_*u_!A_X$ (`dominatedExchange u a k H`) equals `normalizedRefinementSupportMap u k H.flip A`, the map induced by adjunction from $k_!A_X\to a_*u_!A_X$ on constant sheaves.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5 (5.1.5.2, 5.1.5.3), p. 215; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a9.hex_d8.Def_WeilConjectures_Etale_DominatedExchange
import Definitions.hex_8c.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKRefinementNormalizedIndependence

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.dominatedExchange_const {X W Q : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q)
    (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k) (A : Ab.{1}) :
    dominatedExchange u a k H (const X A) = normalizedRefinementSupportMap u k H.flip A := by sorry
