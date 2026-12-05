-- Prove2me | Theorems.hex_4c.hex_0d.Thm_WeilConjectures_Etale_eq_closedPoint_of_tc
-- name    : WeilConjectures.Etale.eq_closedPoint_of_tc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:58:08.49115+00:00
-- url     : https://prove2.me/theorems/4c0daf64-e1ce-5b3f-9257-79329b3cc2ce
-- title:
--   Only the closed point of the strict henselization lies over the base point
-- statement:
--   For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. If $x\in\operatorname{Spec}\mathcal O^{sh}$ maps to the image of $s$ in $\operatorname{Spec}B$, then $x$ is the closed point.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 155.2 (tag 04GP), (4), p. 421. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry WeilConjectures.Etale WeilConjectures.Etale.ShStalk

theorem WeilConjectures.Etale.eq_closedPoint_of_tc {B : Type} [CommRing B] {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B)) (x : Spec (OSh s)) (hx : tc s x = s default) :
    x = IsLocalRing.closedPoint (OSh s) := by sorry
