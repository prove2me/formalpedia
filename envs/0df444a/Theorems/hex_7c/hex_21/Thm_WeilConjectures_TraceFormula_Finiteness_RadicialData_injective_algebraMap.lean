-- Prove2me | Theorems.hex_7c.hex_21.Thm_WeilConjectures_TraceFormula_Finiteness_RadicialData_injective_algebraMap
-- name    : WeilConjectures.TraceFormula.Finiteness.RadicialData.injective_algebraMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:39:41.601401+00:00
-- url     : https://prove2.me/theorems/7c21c7da-74e6-5136-88fa-7e9d1f8b3efa
-- title:
--   A radicial extension of a nonzero localization is injective
-- statement:
--   For radicial data `R` over $A_a$ with $a\ne0$, the map $A_a\to A'$ is injective.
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

theorem WeilConjectures.TraceFormula.Finiteness.RadicialData.injective_algebraMap (ha : a ≠ 0) :
    Function.Injective (algebraMap (Localization.Away a) R.A') := by sorry
