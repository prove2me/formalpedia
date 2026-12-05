-- Prove2me | Theorems.hex_c4.hex_48.Thm_WeilConjectures_Etale_RSStrict_higherFibreClass_transport
-- name    : WeilConjectures.Etale.RSStrict.higherFibreClass_transport
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:33:45.561796+00:00
-- url     : https://prove2.me/theorems/c44864bc-5df7-5dde-a003-00e8870b08e1
-- title:
--   Fibre classes are transported by isomorphisms of direct images
-- statement:
--   For $q:Z\to S$, a geometric point $s$ of $S$ and $z\in H^r(Z,F)$, the fibre class of $z$ at $s$ (Lean `higherFibreClass`) is the germ at $s$ of the global section of $R^rq_*F$ defined by $z$. Let $\pi:P\to S$, $s$ a geometric point of $S$ with algebraically closed field, $a:F\to G$, $E:R^2\pi_*F\cong R^2\pi_*G$ with $E=R^2\pi_*(a)$, $z\in H^2(P,F)$ and $w=a_*(z)$. Then the fibre class of $z$ at $s$ equals $E^{-1}$ applied to the fibre class of $w$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace.Nonreduced
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.RSStrict.higherFibreClass_transport {P S : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (π : P ⟶ S) (s : Spec (.of Ω) ⟶ S) {F G : SmallEtaleAbelianSheaf P}
    (a : F ⟶ G) (E : (higherDirectImage π 2).obj F ≅ (higherDirectImage π 2).obj G)
    (hE : E.hom = (higherDirectImage π 2).map a) (z : F.H 2) (w : G.H 2)
    (hw : Sheaf.H.map a 2 z = w) :
    higherFibreClass π s 2 F z =
      (Scheme.pointSmallEtale s).sheafFiber.map E.inv (higherFibreClass π s 2 G w) := by sorry
