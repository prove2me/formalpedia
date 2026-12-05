-- Prove2me | Theorems.hex_6a.hex_63.Thm_WeilConjectures_PoincareDuality_AcycLocal_clopensDieLocally_of_idem
-- name    : WeilConjectures.PoincareDuality.AcycLocal.clopensDieLocally_of_idem
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:32:20.082686+00:00
-- url     : https://prove2.me/theorems/6a6339d9-891e-5dcf-9c92-5a7b0b723f29
-- title:
--   Clopen subsets die locally if idempotents do
-- statement:
--   Here $f:Y\to\operatorname{Spec}A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ and $a$ a geometric point of $Y$; `fib t g` is the fibre $Y\times_{\operatorname{Spec}A}\operatorname{Spec}K$ of $g$ over $t$. If idempotents die locally at $a$, so do clopen subsets of the fibres.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
variable {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)

theorem WeilConjectures.PoincareDuality.AcycLocal.clopensDieLocally_of_idem (h : IdemDiesLocally t f a) : ClopensDieLocally t f a := by sorry
