-- Prove2me | Theorems.hex_90.hex_d0.Thm_WeakCosmicCensorship_riemann_derivative_contraction
-- name    : WeakCosmicCensorship.riemann_derivative_contraction
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T18:50:32.99331+00:00
-- url     : https://prove2.me/theorems/90d00a3b-c036-517f-b68c-2153447c3ec8
-- title:
--   The derivative half of the pulled-back Riemann tensor
-- statement:
--   Let $\iota:\mathbb{R}^3\to M$ be a $C^2$ embedded slice with Jacobian $J=\partial\iota$ and let the ambient Riemann tensor be contracted with four Jacobian columns along the slice directions $a,b,c,d$. Its derivative part, $\sum_{A,e} g_{Ae}\bigl(\partial_C\Gamma^{e}{}_{DB}-\partial_D\Gamma^{e}{}_{CB}\bigr)J^A{}_aJ^B{}_bJ^C{}_cJ^D{}_d$, equals $\sum_{A,E} g_{AE}J^A{}_a\bigl(\sum_{B,D}J^B{}_bJ^D{}_d\,\partial_c\Gamma^{E}{}_{DB}-\sum_{B,C}J^B{}_bJ^C{}_c\,\partial_d\Gamma^{E}{}_{CB}\bigr)$: the chain rule moves the slice direction into the derivative, with the two Christoffel symbols carrying the remaining slice directions.
-- source:
--   R. M. Wald, *General Relativity* (1984), ch. 3.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
import Definitions.hex_b4.hex_23.Def_wcc_connD
import Definitions.hex_52.hex_8a.Def_wcc_Wmat
open Set Filter Topology StrongCosmicCensorship

namespace WeakCosmicCensorship

theorem riemann_derivative_contraction {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        (pd C (christoffel g e D B) (ι x) -
          pd D (christoffel g e C B) (ι x)))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ B : Fin 4, ∑ D : Fin 4,
                jac34 ι x B b * jac34 ι x D d *
                  pd3 c (fun y => christoffel g E D B (ι y)) x)
              - (∑ B : Fin 4, ∑ C : Fin 4,
                  jac34 ι x B b * jac34 ι x C c *
                    pd3 d (fun y => christoffel g E C B (ι y)) x)) := by sorry

end WeakCosmicCensorship
