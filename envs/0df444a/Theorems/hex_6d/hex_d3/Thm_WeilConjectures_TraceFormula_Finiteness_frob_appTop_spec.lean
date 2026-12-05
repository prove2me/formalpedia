-- Prove2me | Theorems.hex_6d.hex_d3.Thm_WeilConjectures_TraceFormula_Finiteness_frob_appTop_spec
-- name    : WeilConjectures.TraceFormula.Finiteness.frob_appTop_spec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:06:57.175925+00:00
-- url     : https://prove2.me/theorems/6dd32b00-7978-513d-b5d1-da4d79824cfa
-- title:
--   The Frobenius of an affine scheme on global sections
-- statement:
--   If $F$ is an $N$-th Frobenius of $\operatorname{Spec}C$ over $\mathbb F_p$ ($C$ nontrivial), then on global sections $F$ sends $c$ to $c^{p^N}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem WeilConjectures.TraceFormula.Finiteness.frob_appTop_spec {N : ℕ} {C : CommRingCat.{0}} [Nontrivial C]
    {f : Spec C ⟶ Spec (.of (ZMod p))} {F : Spec C ⟶ Spec C} (hF : IsFrobPow p N f F) (c : C) :
    F.appTop ((Scheme.ΓSpecIso C).inv c) = (Scheme.ΓSpecIso C).inv (c ^ p ^ N) := by sorry
