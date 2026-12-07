-- Prove2me | Theorems.hex_8e.hex_e7.Thm_WeakCosmicCensorship_riemann_pullback_eq_connD_values
-- name    : WeakCosmicCensorship.riemann_pullback_eq_connD_values
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T18:50:37.937928+00:00
-- url     : https://prove2.me/theorems/8ee78b05-5daf-54f5-b19a-dba03cabbbaf
-- title:
--   The pulled-back Riemann tensor in terms of covariant derivatives of the Jacobian
-- statement:
--   Combining the two halves: for a $C^2$ embedded slice of a Lorentzian chart whose chart metric is $C^2$ and whose null-frame hypotheses hold at a point $x$ of the slice, the ambient Riemann tensor lowered and contracted with four Jacobian columns equals $\sum g_{AE}J^A{}_a\bigl(\sum J^B{}_bJ^D{}_d\,\partial_c\Gamma^{E}{}_{DB}-\sum J^B{}_bJ^C{}_c\,\partial_d\Gamma^{E}{}_{CB}+\sum_F (W_c)^{E}{}_F(D_d\partial_b\iota^F-\partial_d\partial_b\iota^F)-\sum_F (W_d)^{E}{}_F(D_c\partial_b\iota^F-\partial_c\partial_b\iota^F)\bigr)$. This is the form in which the Gauss identity is assembled: every curvature term is written through the covariant derivative of the Jacobian, and the hypotheses need only $C^2$ regularity, since the identity is not obtained by differentiating the covariant derivative itself.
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

theorem riemann_pullback_eq_connD_values {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ B : Fin 4, ∑ D : Fin 4,
                jac34 ι x B b * jac34 ι x D d *
                  pd3 c (fun y => christoffel g E D B (ι y)) x)
              - (∑ B : Fin 4, ∑ C : Fin 4,
                  jac34 ι x B b * jac34 ι x C c *
                    pd3 d (fun y => christoffel g E C B (ι y)) x)
              + (∑ F : Fin 4,
                  Wmat g ι c x E F *
                    (connD g ι d b F x -
                      pd3 d (fun y => jac34 ι y F b) x))
              - (∑ F : Fin 4,
                  Wmat g ι d x E F *
                    (connD g ι c b F x -
                      pd3 c (fun y => jac34 ι y F b) x))) := by sorry

end WeakCosmicCensorship
