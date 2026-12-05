-- Prove2me | Theorems.hex_86.hex_12.Thm_WeilConjectures_Etale_shriekHomology_baseChange
-- name    : WeilConjectures.Etale.shriekHomology_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:26:57.202048+00:00
-- url     : https://prove2.me/theorems/8612c401-1a3c-5977-aa13-6b3b47f09504
-- title:
--   $H^ej_!\cong j_!H^e$ commutes with base change
-- statement:
--   For a cartesian square $(v_X,j',j,v_P)$ with $j$ an open immersion, $e$ and $K\in D^+(X)$, $v_P^*$ of $H^ej^+_!\cong j_!H^e$ at $K$, followed by $j'_!$ of the base change of $H^e$, equals $H^e$ of the base change $v_P^*j^+_!\cong j'^+_!v_X^*$ followed by $H^ej'^+_!\cong j'_!H^e$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_89.hex_f2.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoBaseChangeDefs

attribute [local instance] WeilConjectures.Etale.o3bc5e5ShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {X P S X' P' S' : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S}
  {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {vX : X' ⟶ X} {vP : P' ⟶ P} {v : S' ⟶ S}

theorem WeilConjectures.Etale.shriekHomology_baseChange (hj : IsPullback vX j' j vP) (e : ℤ)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (smallEtalePullback vP).map ((exactPlusHomologyNatIso (shriek j) e).hom.app K) ≫
        (shriekCartesianIso j vP vX j' hj).hom.app ((DerivedCategory.Plus.homologyFunctor _ e).obj K) ≫
        (shriek j').map ((exactPlusHomologyNatIso (smallEtalePullback vX) e).inv.app K) =
      ((exactPlusHomologyNatIso (smallEtalePullback vP) e).inv.app ((pullPlus (shriek j)).obj K) ≫
        (DerivedCategory.Plus.homologyFunctor _ e).map ((shriekBaseChangePlus hj).hom.app K)) ≫
        (exactPlusHomologyNatIso (shriek j') e).hom.app ((pullPlus (smallEtalePullback vX)).obj K) := by sorry
