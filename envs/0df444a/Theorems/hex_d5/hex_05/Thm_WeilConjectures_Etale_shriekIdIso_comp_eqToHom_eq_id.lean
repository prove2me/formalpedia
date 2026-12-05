-- Prove2me | Theorems.hex_d5.hex_05.Thm_WeilConjectures_Etale_shriekIdIso_comp_eqToHom_eq_id
-- name    : WeilConjectures.Etale.shriekIdIso_comp_eqToHom_eq_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:24.546212+00:00
-- url     : https://prove2.me/theorems/d505df74-5c1e-5d25-86cb-a5e20aa5aea5
-- title:
--   A loop of identity isomorphisms of extension by zero is the identity
-- statement:
--   For a scheme $X$, an abelian sheaf $\Lambda$ on $X_{\text{ét}}$ and the equality $(\mathrm{id}\circ\mathrm{id})_!\Lambda=\mathrm{id}_!\Lambda$, the composite of this equality, $\mathrm{id}_!\cong\mathrm{id}$, its inverse twice and $(\mathrm{id}\circ\mathrm{id})_!\cong\mathrm{id}_!\mathrm{id}_!$ is the identity.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Degree-zero reading of the dominated comparison along an open and closed section”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, 5.1.4 and 5.1.8 (a), pp. 214–219, and Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.shriekIdIso_comp_eqToHom_eq_id (X : Scheme.{0}) (Λ : SmallEtaleAbelianSheaf X)
    (e : (shriek (𝟙 X ≫ 𝟙 X)).obj Λ = (shriek (𝟙 X)).obj Λ) :
    eqToHom e ≫ (shriekIdIso X).hom.app Λ ≫ ((shriekIdIso X).inv.app Λ ≫
      (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj Λ) ≫ (shriekCompIso (𝟙 X) (𝟙 X)).inv.app Λ) = 𝟙 _ := by sorry
