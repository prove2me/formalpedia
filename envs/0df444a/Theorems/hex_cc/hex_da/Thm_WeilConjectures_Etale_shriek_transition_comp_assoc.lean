-- Prove2me | Theorems.hex_cc.hex_da.Thm_WeilConjectures_Etale_shriek_transition_comp_assoc
-- name    : WeilConjectures.Etale.shriek_transition_comp_assoc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:22.651529+00:00
-- url     : https://prove2.me/theorems/ccda76f7-90df-543d-984f-e1fa18893458
-- title:
--   Extension by zero of a transition, against the associativity isomorphisms
-- statement:
--   For open immersions $b:W'\to W$, $\iota:W\to U$, $j:U\to P$, abelian sheaves $F$ on $W'$, $G$ on $W$ and $\mu:b_!F\to G$, $j_!$ of $(b\circ\iota)_!F\cong\iota_!b_!F\to\iota_!G$ followed by $j_!\iota_!\cong(\iota\circ j)_!$ equals $(b\circ\iota\circ j)_!F$ rearranged by associativity and $(\iota\circ j)_!(\mu)$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Faces of the chart base traces”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359 ((Var 3), $e=0$, for an open immersion); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 c), pp. 359–360. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.shriek_transition_comp_assoc {W' W U P : Scheme.{0}} (b : W' ⟶ W) [IsOpenImmersion b] (ι : W ⟶ U)
    [IsOpenImmersion ι] (j : U ⟶ P) [IsOpenImmersion j] (F : SmallEtaleAbelianSheaf W')
    (G : SmallEtaleAbelianSheaf W) (μ : (shriek b).obj F ⟶ G) :
    (shriek j).map ((shriekCompIso b ι).hom.app F ≫ (shriek ι).map μ) ≫ (shriekCompIso ι j).inv.app G =
      (shriekCompIso (b ≫ ι) j).inv.app F ≫
        (eqToHom (by simp only [Category.assoc]) : shriek ((b ≫ ι) ≫ j) ⟶ shriek (b ≫ ι ≫ j)).app F ≫
        (shriekCompIso b (ι ≫ j)).hom.app F ≫ (shriek (ι ≫ j)).map μ := by sorry
