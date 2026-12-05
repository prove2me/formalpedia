-- Prove2me | Theorems.hex_a5.hex_3a.Thm_WeilConjectures_PoincareDuality_TraceFK_higherGlobalSection_baseChange
-- name    : WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:18.74507+00:00
-- url     : https://prove2.me/theorems/a53a83a7-0127-5a52-b731-b177e62c4685
-- title:
--   Global classes in higher direct images commute with base change
-- statement:
--   For a pullback square with $f$, $f'$ quasi-compact and quasi-separated, the image of $x\in H^q(Y,F)$ in $\Gamma(R^qf_*F)$, base changed, is the image of the restriction of $x$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
  {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_baseChange
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f'] (q : ℕ) {F : SmallEtaleAbelianSheaf Y}
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) F q) :
    ((higherDirectImage f' q).obj ((smallEtalePullback g').obj F)).obj.map (tZ g).op
      ((higherDirectImageToPush h q F).hom.app (op (topEtale X)) (higherGlobalSection f q x)) =
        higherGlobalSection f' q (res g' F q x) := by sorry
