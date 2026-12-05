-- Prove2me | Theorems.hex_9c.hex_4c.Thm_WeilConjectures_TraceFormula_Finiteness_RadicialData_exists_isUnit
-- name    : WeilConjectures.TraceFormula.Finiteness.RadicialData.exists_isUnit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:31.15215+00:00
-- url     : https://prove2.me/theorems/9c4ccaba-a5ed-5ba3-bcc8-8a71fece1341
-- title:
--   Inverting an element of a radicial extension from below
-- statement:
--   Let `R` be radicial data over $A_a$ with $a\ne0$, and $b\ne0$ in $A'$. There is $c\ne0$ in $A$, nonzero in $A'$, such that $b$ becomes a unit in $A'_c$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open RadicialData
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {a : A}
  (R : RadicialData K A a)
set_option backward.isDefEq.respectTransparency.types false
variable [IsDomain A]

theorem WeilConjectures.TraceFormula.Finiteness.RadicialData.exists_isUnit (ha : a ≠ 0) (b : R.A') (hb : b ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ algebraMap A R.A' c ≠ 0 ∧
      IsUnit (algebraMap R.A' (Localization.Away (algebraMap A R.A' c)) b) := by sorry
