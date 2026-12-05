-- Prove2me | Theorems.hex_98.hex_19.Thm_WeilConjectures_Etale_forgetSupport_comp
-- name    : WeilConjectures.Etale.forgetSupport_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:33.437638+00:00
-- url     : https://prove2.me/theorems/98197d59-9063-5b76-93c6-0459c9bd99dc
-- title:
--   Transitivity of forgetting supports along a composite of open immersions
-- statement:
--   Let $\iota:W\to U$ and $j:U\to P$ be open immersions and $p:P\to Y$. The natural map `forgetSupport (ι ≫ j) p` from $(\iota j)_!(p j\iota)^*$ to the ambient functor equals the map $(\iota j)_!(pj\iota)^*\to j_!(pj)^*$ — given by $(pj\iota)^*\cong\iota^*(pj)^*$ (`smallEtalePullbackComp`, with associativity), $(j\iota)_!\cong j_!\iota_!$ (`shriekCompIso`) and $j_!$ of the counit $\iota_!\iota^*\to\mathrm{id}$ (via `restrIsoPullback`) — followed by `forgetSupport j p`.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3 (Var 3), pp. 263–264. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111 (pseudofunctors: composition isomorphisms with unit and associativity conditions); Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65) and Lemma 4.24.9 (tag 0DV0), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

theorem WeilConjectures.Etale.forgetSupport_comp {W U P Y : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι] (j : U ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ Y) :
    forgetSupport (ι ≫ j) p =
      (Functor.whiskerRight (eqToHom (congrArg smallEtalePullback (Category.assoc ι j p)) ≫
          (smallEtalePullbackComp ι (j ≫ p)).hom) (shriek (ι ≫ j)) ≫
        Functor.whiskerLeft (smallEtalePullback (j ≫ p) ⋙ smallEtalePullback ι) (shriekCompIso ι j).hom ≫
        (Functor.associator (smallEtalePullback (j ≫ p)) (smallEtalePullback ι) (shriek ι ⋙ shriek j)).hom ≫
        Functor.whiskerLeft (smallEtalePullback (j ≫ p))
          ((Functor.associator (smallEtalePullback ι) (shriek ι) (shriek j)).inv ≫
            Functor.whiskerRight (Functor.whiskerRight (restrIsoPullback ι).inv (shriek ι) ≫ (shriekAdj ι).counit)
              (shriek j) ≫ (shriek j).leftUnitor.hom)) ≫
      forgetSupport j p := by sorry
