-- Prove2me | Theorems.hex_be.hex_4d.Thm_WeilConjectures_Etale_ShStalk_topEt_hom_ext
-- name    : WeilConjectures.Etale.ShStalk.topEt_hom_ext
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:22:36.03206+00:00
-- url     : https://prove2.me/theorems/be4dff48-f017-5bc2-9c2d-570712329f05
-- title:
--   Maps from the final object to an iterated base change are determined by their projection
-- statement:
--   For $c:T\to Y$, $f:Y\to X$, an étale $X$-object $V$ (universe $u$) and two maps $u,v$ from the final étale object of $T$ to the base change of $V$ along $f\circ c$ (iterated), if $u$ and $v$ agree after projecting to $V$, then $u=v$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
open ProLim

theorem WeilConjectures.Etale.ShStalk.topEt_hom_ext {T Y X : Scheme.{u}} (c : T ⟶ Y) (f : Y ⟶ X) (V : X.Etale)
    (u v : topEt T ⟶ (smallEtaleBaseChange c).obj ((smallEtaleBaseChange f).obj V))
    (huv : u.left ≫ pullback.fst _ c ≫ pullback.fst V.hom f =
      v.left ≫ pullback.fst _ c ≫ pullback.fst V.hom f) : u = v := by sorry
