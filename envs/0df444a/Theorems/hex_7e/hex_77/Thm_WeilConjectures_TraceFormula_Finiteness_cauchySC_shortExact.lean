-- Prove2me | Theorems.hex_7e.hex_77.Thm_WeilConjectures_TraceFormula_Finiteness_cauchySC_shortExact
-- name    : WeilConjectures.TraceFormula.Finiteness.cauchySC_shortExact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:09:50.357015+00:00
-- url     : https://prove2.me/theorems/7e772f3c-baed-52c4-bf63-9f732edbbfe6
-- title:
--   The short complex of an element of order ℓ is exact
-- statement:
--   If $x\in M$ has additive order $\ell\ne0$, then $0\to\mathbb Z/\ell\to M\to M/\langle x\rangle\to0$ (`cauchySC`) is short exact.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Finiteness.cauchySC_shortExact (M : Ab.{1}) (ℓ : ℕ) [NeZero ℓ] (x : ToType M)
    (hx : addOrderOf x = ℓ) :
    (cauchySC M ℓ x (by rw [← hx]; exact addOrderOf_nsmul_eq_zero x)).ShortExact := by sorry
