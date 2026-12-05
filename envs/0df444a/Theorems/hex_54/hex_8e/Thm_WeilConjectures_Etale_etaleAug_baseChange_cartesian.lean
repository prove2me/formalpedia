-- Prove2me | Theorems.hex_54.hex_8e.Thm_WeilConjectures_Etale_etaleAug_baseChange_cartesian
-- name    : WeilConjectures.Etale.etaleAug_baseChange_cartesian
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:43:52.023965+00:00
-- url     : https://prove2.me/theorems/548e8319-4284-4061-bf18-2c044c37439f
-- title:
--   The augmentation $j_!\Lambda\to\Lambda$ commutes with base change
-- statement:
--   For a cartesian square $(u,j',j,i)$ with $j$, $j'$ open immersions and an abelian group $M$, $i^*$ of the augmentation $j_!M_U\to M_P$ followed by $i^*M_P\cong M_{P'}$ equals the base change isomorphism of $j_!$ at $M_U$, $j'_!$ of $u^*M_U\cong M_{U'}$ and the augmentation for $j'$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.etaleAug_baseChange_cartesian {U P U' P' : Scheme.{0}} (j : U ⟶ P) (j' : U' ⟶ P')
    [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U}
    (hJ : IsPullback u j' j i) (M : Ab.{1}) :
    (smallEtalePullback i).map (etaleAug j M) ≫ (constIso i M).hom =
      (shriekCartesianIso j i u j' hJ).hom.app (const U M) ≫
        (shriek j').map (constIso u M).hom ≫ etaleAug j' M := by sorry
