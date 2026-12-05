-- Prove2me | Theorems.hex_b7.hex_ee.Thm_WeilConjectures_CurveTrace_Nonreduced_exists_ringEquiv_stalk_pullback_closedImmersion
-- name    : WeilConjectures.CurveTrace.Nonreduced.exists_ringEquiv_stalk_pullback_closedImmersion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:51.568066+00:00
-- url     : https://prove2.me/theorems/b7eec09b-5057-5bf5-a77a-22a7491973c1
-- title:
--   Local rings of a base change of a closed immersion are quotients
-- statement:
--   Let $i:X'\to\operatorname{Spec}R$ be a closed immersion with ideal $I$, $g:Z\to\operatorname{Spec}R$, and $w$ a point of $X'\times_{\operatorname{Spec}R}Z$ over $z\in Z$. Then $\mathcal O_w\cong\mathcal O_{Z,z}/I\mathcal O_{Z,z}$, the stalk map of the projection to $Z$ corresponding to the canonical surjection.
-- source:
--   Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.10.1 (tag 01IN), p. 17, and Lemma 26.17.5 (tag 01JT), p. 32; Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.12.9 (tag 00DD), p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

theorem WeilConjectures.CurveTrace.Nonreduced.exists_ringEquiv_stalk_pullback_closedImmersion {R : Type u} [CommRing R] {X' Z : Scheme.{u}}
    (i : X' ⟶ Spec (CommRingCat.of R)) [IsClosedImmersion i] (g : Z ⟶ Spec (CommRingCat.of R))
    (w : ↥(pullback i g)) :
    ∃ e : (pullback i g).presheaf.stalk w ≃+*
        (Z.presheaf.stalk ((pullback.snd i g).base w) ⧸
          (RingHom.ker (i.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).map
            ((Z.presheaf.germ ⊤ ((pullback.snd i g).base w) trivial).hom.comp
              (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom))),
      ∀ b : Z.presheaf.stalk ((pullback.snd i g).base w),
        e (((pullback.snd i g).stalkMap w).hom b) = Ideal.Quotient.mk _ b := by sorry
