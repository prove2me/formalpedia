-- Prove2me | Theorems.hex_99.hex_d9.Thm_WeilConjectures_Etale_stalkHom_bcMap
-- name    : WeilConjectures.Etale.stalkHom_bcMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:07:34.952916+00:00
-- url     : https://prove2.me/theorems/99d94798-8e6e-5c07-89cb-0373e7bd68c1
-- title:
--   Stalks of the finite base change map, point by point
-- statement:
--   Consider a cartesian square $Y'=Y\times_XX'$ with $f:Y\to X$, $g:X'\to X$, and a geometric point $s':\operatorname{Spec}\Omega\to X'$ with $\Omega$ algebraically closed. For an abelian sheaf $G$ on $Y_{ét}$, a stalk $z$ of $f_*G$ at $g\circ s'$ and a point $t'$ of the fibre of $f'$ over $s'$, the component at $t'$ of the stalk of the base change map $g^{*}f_*G\to f'_*g'^{*}G$ applied to $z$ equals the component of $z$ at the corresponding point $g'\circ t'$ of the fibre of $f$ over $g\circ s'$, transported by the stalk isomorphism of $g'^{*}$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 800000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959): finite pushforward commutes with arbitrary base change, p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s' : Spec (.of Ω) ⟶ X')
set_option maxHeartbeats 800000

theorem WeilConjectures.Etale.stalkHom_bcMap (G : SmallEtaleAbelianSheaf Y)
    (z : ToType ((Scheme.pointSmallEtale (s' ≫ g)).sheafFiber.obj ((smallEtalePushforward f).obj G)))
    (t' : FibPt f' s') :
    stalkHom f' s' ((smallEtalePullback g').obj G)
        ((Scheme.pointSmallEtale s').sheafFiber.map ((bcMap h).app G)
          ((sheafFiberPullbackIso g s').hom.app ((smallEtalePushforward f).obj G) z)) t' =
      (sheafFiberPullbackIso g' t'.1).hom.app G
        (stalkHom f (s' ≫ g) G z (fibPtEquiv h s' t')) := by sorry
