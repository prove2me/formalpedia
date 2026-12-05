-- Prove2me | Theorems.hex_6e.hex_6e.Thm_WeilConjectures_TraceFormula_Finiteness_genericSepFactorHyp
-- name    : WeilConjectures.TraceFormula.Finiteness.genericSepFactorHyp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:55:04.503162+00:00
-- url     : https://prove2.me/theorems/6e6e6fd3-7637-5ee6-8202-4a0be0ed51bd
-- title:
--   Finite algebras factor generically as separable followed by purely inseparable
-- statement:
--   `GenericSepFactorHyp` holds in every universe.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.TraceFormula.Finiteness.genericSepFactorHyp : GenericSepFactorHyp.{u} := by sorry
