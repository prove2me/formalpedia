-- Prove2me | Theorems.hex_8b.hex_59.Thm_WeilConjectures_Etale_etaleAug_baseChange_etale
-- name    : WeilConjectures.Etale.etaleAug_baseChange_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:31.251371+00:00
-- url     : https://prove2.me/theorems/8b59a933-4e98-51b5-a98c-e93cd24c8cc7
-- title:
--   Base change of the augmentation of an étale morphism
-- statement:
--   Let $j:U\to W$ be étale, $g:Y\to W$, and $U'=U\times_WY$ with projections $u:U'\to U$ and $j':U'\to Y$ ($j'$ étale), and $\Lambda$ an abelian group. Under the identifications $g^*j_!\cong j'_!u^*$ and $u^*\Lambda\cong\Lambda$, $g^*$ of the augmentation $j_!\Lambda\to\Lambda$ is the augmentation $j'_!\Lambda\to\Lambda$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Lemma 8.2 (3): compatibility of $f_!$ with base change, p. 82 (PDF p. 98). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

theorem WeilConjectures.Etale.etaleAug_baseChange_etale {U W Y U' : Scheme.{0}} (j : U ⟶ W) [Etale j]
    (g : Y ⟶ W) (u : U' ⟶ U) (j' : U' ⟶ Y) [Etale j'] (h : IsPullback u j' j g) (Λ : Ab.{1}) :
    (smallEtalePullback g).map (etaleAug j Λ) ≫ (constIso g Λ).hom =
      (shriekCartesianIso j g u j' h).hom.app (const U Λ) ≫ (shriek j').map (constIso u Λ).hom ≫
        etaleAug j' Λ := by sorry
