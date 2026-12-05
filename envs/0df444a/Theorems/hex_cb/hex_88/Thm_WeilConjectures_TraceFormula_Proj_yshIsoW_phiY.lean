-- Prove2me | Theorems.hex_cb.hex_88.Thm_WeilConjectures_TraceFormula_Proj_yshIsoW_phiY
-- name    : WeilConjectures.TraceFormula.Proj.yshIsoW_phiY
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:02:41.983398+00:00
-- url     : https://prove2.me/theorems/cb88a581-8dd6-5201-bb13-1f3e6f2d4e88
-- title:
--   Compatibility of the identification with the projective line
-- statement:
--   The identification `yshIsoW` is compatible with the comparison maps of the two base changes.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ULift.algebra'
variable {W Y : Scheme.{0}} {f : Y ⟶ W} [QuasiCompact f] [QuasiSeparated f]
  {q : Y ⟶ P1 (ULift.{0} ℤ)} {c : W ⟶ SZ} (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ W)
variable {W' Y' : Scheme.{0}} {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) (s' : Spec (.of Ω) ⟶ W')

theorem WeilConjectures.TraceFormula.Proj.yshIsoW_phiY :
    letI := (rho g s').hom.toAlgebra
    (yshIsoW (h.paste_horiz hY) s').hom ≫ phiY h s' =
      P1.bcMap (OSh (s' ≫ g)) (OSh s') ≫ (yshIsoW hY (s' ≫ g)).hom := by sorry
