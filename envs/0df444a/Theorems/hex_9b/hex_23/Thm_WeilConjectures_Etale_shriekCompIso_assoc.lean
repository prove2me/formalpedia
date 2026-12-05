-- Prove2me | Theorems.hex_9b.hex_23.Thm_WeilConjectures_Etale_shriekCompIso_assoc
-- name    : WeilConjectures.Etale.shriekCompIso_assoc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:43:57.048996+00:00
-- url     : https://prove2.me/theorems/9b235ee5-c489-50d0-aabf-5876c68d368c
-- title:
--   Associativity of the composition isomorphisms of extensions by zero
-- statement:
--   For étale $a:U\to V$, $b:V\to W$, $c:W\to Z$ and a sheaf $F$ on $U$, the two identifications of $(abc)_!F$ with $c_!b_!a_!F$ built from the composition isomorphisms $(xy)_!\cong y_!x_!$ (`shriekCompIso`) agree.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8 (i), pp. 216–219, and 3.3.2, p. 195; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bd.hex_21.Def_WeilConjectures_Etale_ShriekCompIsoAssocDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
universe u

theorem WeilConjectures.Etale.shriekCompIso_assoc {U V W Z : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ Z) [Etale a] [Etale b]
    [Etale c] (F : SmallEtaleAbelianSheaf U) :
    (shriekCompIso a (b ≫ c)).hom.app F ≫ (shriekCompIso b c).hom.app ((shriek a).obj F) =
      eqToHom (by rw [shriek_congr_fun (Category.assoc a b c).symm]) ≫ (shriekCompIso (a ≫ b) c).hom.app F ≫
        (shriek c).map ((shriekCompIso a b).hom.app F) := by sorry
