-- Prove2me | Theorems.hex_74.hex_6d.Thm_WeilConjectures_TraceFormula_Finiteness_genericPushforwardLcc
-- name    : WeilConjectures.TraceFormula.Finiteness.genericPushforwardLcc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:56:01.098843+00:00
-- url     : https://prove2.me/theorems/746dc534-1e93-4166-b6f7-0510eab00c16
-- title:
--   Generic local constancy of finite pushforwards
-- statement:
--   `RadicialPushforwardHyp` and `GenericSepFactorHyp` imply `GenericPushforwardLcc`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct
open WeilConjectures.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem WeilConjectures.TraceFormula.Finiteness.genericPushforwardLcc (hrad : RadicialPushforwardHyp.{u})
    (hsep : GenericSepFactorHyp.{u}) : GenericPushforwardLcc.{u} := by sorry
