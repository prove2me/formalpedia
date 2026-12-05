-- Prove2me | Theorems.hex_cb.hex_e6.Thm_WeilConjectures_TraceFormula_Finiteness_isIntegral_U_primeB
-- name    : WeilConjectures.TraceFormula.Finiteness.isIntegral_U_primeB
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:33.410135+00:00
-- url     : https://prove2.me/theorems/cbe67d59-6b31-5a43-910d-8d5fb8172df6
-- title:
--   The base-changed cover over a radicial extension is integral
-- statement:
--   For radicial data `R` over $A_a$ with $a\ne0$, the base change $U'_{A'}$ of the cover is integral.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] [IsDomain A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A)
  [IsClosedImmersion i0] {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]
  [Etale p] [IsIntegral U']
variable {K : Type} [Field K] [Algebra K A]

theorem WeilConjectures.TraceFormula.Finiteness.isIntegral_U_primeB {a : A} (ha : a ≠ 0) (R : RadicialData K A a) :
    AlgebraicGeometry.IsIntegral (U'B i0 p R.A') := by sorry
