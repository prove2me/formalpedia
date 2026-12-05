-- Prove2me | Theorems.hex_61.hex_c3.Thm_WeilConjectures_TraceFormula_Proj_hasESurj_Ysh
-- name    : WeilConjectures.TraceFormula.Proj.hasESurj_Ysh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:54.099151+00:00
-- url     : https://prove2.me/theorems/61c3b613-6c19-5f91-84ca-2a536177894f
-- title:
--   Surjectivity on the strict henselization of a base change
-- statement:
--   `HasESurj` holds for the base change of $Y$ to the strict henselization at the geometric point $t$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_09.hex_ca.Def_WeilConjectures_TraceFormula_ProjESurjPts

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.P1Proper WeilConjectures.P1Proper.OShLocal WeilConjectures.P1Proper.FFaith
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {U : Scheme.{0}} (g : U ⟶ Spec (.of A)) [LocallyOfFiniteType g]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))
include K

theorem WeilConjectures.TraceFormula.Proj.hasESurj_Ysh : HasESurj (pullback g (tc t)) := by sorry
