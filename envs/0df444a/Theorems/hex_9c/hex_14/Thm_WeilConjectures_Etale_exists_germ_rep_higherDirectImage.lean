-- Prove2me | Theorems.hex_9c.hex_14.Thm_WeilConjectures_Etale_exists_germ_rep_higherDirectImage
-- name    : WeilConjectures.Etale.exists_germ_rep_higherDirectImage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:28.941837+00:00
-- url     : https://prove2.me/theorems/9c144b37-c056-58af-bc8d-1e818aaa19b6
-- title:
--   Germs of higher direct images come from affine étale neighbourhoods
-- statement:
--   Let $f:Y\to X$, $q\in\mathbb N$, $G$ an abelian sheaf on $Y_{\mathrm{et}}$ and $s$ a geometric point of $X$. Every element $z$ of the stalk $(R^qf_*G)_s$ is the germ of the image of a class $x\in H^q(Y\times_XV,G)$ for some affine étale $V\to X$ with a point over $s$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8): $R^pf_*F$ is the sheaf associated to $V\mapsto H^p(X\times_YV,F)$, p. 76. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), the strict henselization as a colimit over étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

theorem WeilConjectures.Etale.exists_germ_rep_higherDirectImage {X Y : Scheme.{0}} (f : Y ⟶ X) (q : ℕ)
    (G : SmallEtaleAbelianSheaf Y) {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj G))) :
    ∃ (V : X.Etale) (_ : IsAffine V.left) (v : (Scheme.pointSmallEtale s).fiber.obj V)
      (x : ToType ((relHPre f q G).obj (op V))),
      (Scheme.pointSmallEtale s).toPresheafFiber V v ((higherDirectImage f q).obj G).obj
        ((toHigherDirectImage f q G).app (op V) x) = z := by sorry
