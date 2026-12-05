-- Prove2me | Theorems.hex_96.hex_67.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isFrobPow
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_isFrobPow
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:06:54.569355+00:00
-- url     : https://prove2.me/theorems/9667cb84-de12-5f16-8e9b-0ad95cad66cd
-- title:
--   Frobenius powers exist
-- statement:
--   Every scheme over $\mathbb F_p$ has an $N$-th Frobenius endomorphism, for every $N$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]

theorem WeilConjectures.TraceFormula.Finiteness.exists_isFrobPow (N : ℕ) {X : Scheme.{0}} (f : X ⟶ Spec (.of (ZMod p))) :
    ∃ F, IsFrobPow p N f F := by sorry
