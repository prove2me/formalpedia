-- Prove2me | Theorems.hex_75.hex_30.Thm_WeilConjectures_TraceFormula_Finiteness_radicialPushforwardHyp
-- name    : WeilConjectures.TraceFormula.Finiteness.radicialPushforwardHyp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:32.832152+00:00
-- url     : https://prove2.me/theorems/753076e9-8a87-586c-9b4d-40d3b5703804
-- title:
--   Radicial pushforward preserves finite locally constant sheaves
-- statement:
--   `RadicialPushforwardHyp` holds: for every purely inseparable finite factor $\beta:C\to D$, pushforward along $\operatorname{Spec}\beta$ preserves finite locally constant sheaves.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.radicialPushforwardHyp : RadicialPushforwardHyp.{0} := by sorry
