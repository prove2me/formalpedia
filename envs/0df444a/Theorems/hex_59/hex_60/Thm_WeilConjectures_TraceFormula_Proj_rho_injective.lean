-- Prove2me | Theorems.hex_59.hex_60.Thm_WeilConjectures_TraceFormula_Proj_rho_injective
-- name    : WeilConjectures.TraceFormula.Proj.rho_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:43.30115+00:00
-- url     : https://prove2.me/theorems/59604d19-1de7-5495-b4b2-7200bfa452a3
-- title:
--   The map of strict henselizations along a limit is injective
-- statement:
--   In the limit situation, the map `rho p s'` of strict henselizations is injective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I] {E : I ⥤ Y.Etale}
  [∀ i, IsAffine (E.obj i).left] {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ c.pt)
variable (l : I)
  (W : (E.obj l).left.Etale)
  [IsAffine W.left]
include hc hp

theorem WeilConjectures.TraceFormula.Proj.rho_injective : Function.Injective (rho p s') := by sorry
