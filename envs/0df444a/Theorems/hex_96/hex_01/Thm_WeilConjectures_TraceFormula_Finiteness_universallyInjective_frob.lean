-- Prove2me | Theorems.hex_96.hex_01.Thm_WeilConjectures_TraceFormula_Finiteness_universallyInjective_frob
-- name    : WeilConjectures.TraceFormula.Finiteness.universallyInjective_frob
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:07:06.957374+00:00
-- url     : https://prove2.me/theorems/960104e1-379d-5fc7-9e96-89a4a1e6e92f
-- title:
--   Frobenius powers are universally injective
-- statement:
--   An $N$-th Frobenius endomorphism of a scheme over $\mathbb F_p$ is universally injective.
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

theorem WeilConjectures.TraceFormula.Finiteness.universallyInjective_frob {N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of (ZMod p))}
    {F : X ⟶ X} (hF : IsFrobPow p N f F) : UniversallyInjective F := by sorry
