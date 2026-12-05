-- Prove2me | Theorems.hex_84.hex_88.Thm_WeilConjectures_P1Proper_N18_isZero_higherDirectImage_finite
-- name    : WeilConjectures.P1Proper.N18.isZero_higherDirectImage_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:39.51417+00:00
-- url     : https://prove2.me/theorems/8488ae49-9d29-5c63-8178-7021339fc02d
-- title:
--   Higher direct images along a finite morphism vanish
-- statement:
--   For a finite morphism $f:Y\to X$, every abelian sheaf $G$ on $Y_{\mathrm{et}}$ and $n\in\mathbb N$: $R^{n+1}f_*G=0$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83–84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X)

theorem WeilConjectures.P1Proper.N18.isZero_higherDirectImage_finite [IsFinite f] (G : SmallEtaleAbelianSheaf Y) (n : ℕ) :
    IsZero ((higherDirectImage f (n + 1)).obj G) := by sorry
