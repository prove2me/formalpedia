-- Prove2me | Theorems.hex_a9.hex_15.Thm_WeilConjectures_Etale_shriekAdj_counit_comp_app
-- name    : WeilConjectures.Etale.shriekAdj_counit_comp_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:29.451179+00:00
-- url     : https://prove2.me/theorems/a9153609-e8c7-5eef-978e-0775cde792cd
-- title:
--   The counit of extension by zero along a composite of étale maps
-- statement:
--   Let $\iota:W\to U$ and $j:U\to P$ be étale and $M$ an abelian étale sheaf on $P$. The counit of $(j\iota)_!\dashv(j\iota)^*$ at $M$ equals the composite of $(j\iota)_!\cong j_!\iota_!$ (`shriekCompIso`), $j_!\iota_!$ of the restriction composition isomorphism (`restrCompIso`), $j_!$ of the counit of $\iota$ at $j^*M$, and the counit of $j$ at $M$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65) and Lemma 4.24.9 (tag 0DV0), p. 38; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5), p. 90 (conjugate transformations of adjoint functors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.shriekAdj_counit_comp_app {W U P : Scheme.{0}} (ι : W ⟶ U) [Etale ι] (j : U ⟶ P) [Etale j]
    (M : SmallEtaleAbelianSheaf P) :
    (shriekAdj (ι ≫ j)).counit.app M =
      (shriekCompIso ι j).hom.app ((restr (ι ≫ j)).obj M) ≫
        (shriek j).map ((shriek ι).map ((restrCompIso ι j).hom.app M)) ≫
          (shriek j).map ((shriekAdj ι).counit.app ((restr j).obj M)) ≫ (shriekAdj j).counit.app M := by sorry
