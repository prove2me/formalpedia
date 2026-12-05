-- Prove2me | Theorems.hex_ce.hex_50.Thm_WeilConjectures_HigherDirectImage_Sp_exists_fac_geomPt
-- name    : WeilConjectures.HigherDirectImage.Sp.exists_fac_geomPt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:34.809189+00:00
-- url     : https://prove2.me/theorems/ce50fa71-d492-507f-95e7-379c236b7ffc
-- title:
--   Geometric points lying over a point factor through its separable closure geometric point
-- statement:
--   Let $T$ be a scheme, $t\in T$ and $p:\operatorname{Spec}\Omega\to T$ a geometric point ($\Omega$ separably closed) with image $t$. Then $p$ factors through the geometric point $\operatorname{Spec}\kappa(t)^{\mathrm{sep}}\to T$ (`geomPt T t`).
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open WeilConjectures.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{u}}
variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

theorem WeilConjectures.HigherDirectImage.Sp.exists_fac_geomPt {T : Scheme.{u}} (p : Spec (.of Ω) ⟶ T) {t : T} (hp : p default = t) :
    ∃ e : Spec (.of Ω) ⟶ Spec (.of (SeparableClosure (T.residueField t))),
      e ≫ geomPt T t = p := by sorry
