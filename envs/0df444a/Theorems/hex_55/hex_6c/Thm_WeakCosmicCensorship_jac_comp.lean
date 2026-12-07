-- Prove2me | Theorems.hex_55.hex_6c.Thm_WeakCosmicCensorship_jac_comp
-- name    : WeakCosmicCensorship.jac_comp
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T12:53:11.986496+00:00
-- url     : https://prove2.me/theorems/556c345b-5175-5efa-ad58-7beb89d41c8a
-- title:
--   The Jacobian of a composition
-- statement:
--   For differentiable maps $F,G:\mathbb{R}^4\to\mathbb{R}^4$, the Jacobian of the composite at $x$ is the product of the Jacobians:
--   $$J(F\circ G)(x)=J F(G(x))\,J G(x).$$
--   This is the matrix form of the chain rule.  It is what makes isometry witnesses of developments compose: the metric pulled back through $F\circ G$ is the metric pulled back first through $G$ and then through $F$.
-- source:
--   Standard Fréchet chain rule; Y. Choquet-Bruhat and R. Geroch, Comm. Math. Phys. 14 (1969), 329–335.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem jac_comp (F G : Coords → Coords) (x : Coords)
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    jac (F ∘ G) x = jac F (G x) * jac G x := by sorry
end WeakCosmicCensorship
