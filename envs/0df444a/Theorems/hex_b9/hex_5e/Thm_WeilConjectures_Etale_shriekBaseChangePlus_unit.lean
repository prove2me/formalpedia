-- Prove2me | Theorems.hex_b9.hex_5e.Thm_WeilConjectures_Etale_shriekBaseChangePlus_unit
-- name    : WeilConjectures.Etale.shriekBaseChangePlus_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:12.603557+00:00
-- url     : https://prove2.me/theorems/b95ebc5b-8125-5a3a-8edf-178f928653fa
-- title:
--   Base change of the unit of $j_!\dashv j^*$
-- statement:
--   For a cartesian square $(u,j',j,i)$ with $j$, $j'$ open immersions and $N\in D^+(U)$, $u^*$ of the unit $N\cong j^*j_!N$, followed by the restriction base change and $j'^*$ of the base change of $j_!$, is the unit $u^*N\cong j'^*j'_!u^*N$.
--   `shriekBaseChangePlus h` is the base change isomorphism $v_P^*j_!\cong j'_!v_U^*$ on $D^+$ for a cartesian square $h$ over an open immersion $j$, and `restrBaseChangePlus h` the restriction isomorphism $j'^*v_P^*\cong v_U^*j^*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, (5.1.3.2), p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_2a.Def_WeilConjectures_Etale_RestrBaseChangePlusShriekCompDefs

attribute [local instance] WeilConjectures.Etale.o3bc5fhSolShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological

open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (openShriekUnitNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.shriekBaseChangePlus_unit {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j]
    {i : P' ⟶ P} {u : U' ⟶ U} {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i)
    (N : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (pullPlus (smallEtalePullback u)).map ((openShriekUnitNatIso j).hom.app N) ≫
        (restrBaseChangePlus h).hom.app ((pullPlus (shriek j)).obj N) ≫
        (pullPlus (restr j')).map ((shriekBaseChangePlus h).hom.app N) =
      (openShriekUnitNatIso j').hom.app ((pullPlus (smallEtalePullback u)).obj N) := by sorry
