-- Prove2me | Theorems.hex_d2.hex_ec.Thm_WeilConjectures_Etale_openShriekUnitNatIso_single
-- name    : WeilConjectures.Etale.openShriekUnitNatIso_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:59.953146+00:00
-- url     : https://prove2.me/theorems/d2ec0cab-c7db-5216-abd8-03985222157f
-- title:
--   The derived unit of $j_!\dashv j^*$ on a single complex
-- statement:
--   For an open immersion $j$, a sheaf $G$ and $n$, the derived unit $G[n]\cong j^*j_!G[n]$ followed by the identifications of $j_!^+$ and $j^{*+}$ with single complexes is the unit $G\to j^*j_!G$ placed in degree $n$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.6, p. 216; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.70.4 (tag 0F70), p. 114; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_53.Def_WeilConjectures_Etale_OpenShriekUnitNatIsoSingleDefs

attribute [local instance] WeilConjectures.Etale.sq10c2ShriekFiniteLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (openShriekUnitNatIso exactPlusSingleNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.openShriekUnitNatIso_single {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    (G : SmallEtaleAbelianSheaf X) (n : ℤ) :
    (openShriekUnitNatIso j).hom.app ((DerivedCategory.Plus.singleFunctor _ n).obj G) ≫
        (pullPlus (restr j)).map ((exactPlusSingleNatIso (shriek j) n).hom.app G) ≫
        (exactPlusSingleNatIso (restr j) n).hom.app ((shriek j).obj G) =
      (DerivedCategory.Plus.singleFunctor _ n).map ((shriekAdj j).unit.app G) := by sorry
