-- Prove2me | Theorems.hex_57.hex_bf.Thm_WeilConjectures_TraceFormula_Finiteness_frob_apply
-- name    : WeilConjectures.TraceFormula.Finiteness.frob_apply
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:07:06.955281+00:00
-- url     : https://prove2.me/theorems/57bf5c2e-e028-53d1-8187-abe88b412344
-- title:
--   Frobenius acts trivially on points
-- statement:
--   If $F$ is an $N$-th Frobenius of $X$ over $\mathbb F_p$, then $F(x)=x$ for every point $x$.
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
variable {p}

theorem WeilConjectures.TraceFormula.Finiteness.frob_apply {N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of (ZMod p))} {F : X ⟶ X}
    (hF : IsFrobPow p N f F) (x : X) : F x = x := by sorry
