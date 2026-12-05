-- Prove2me | Theorems.hex_91.hex_9c.Thm_WeilConjectures_PoincareDuality_AcycLocal_idemDiesLocally_of_milnor
-- name    : WeilConjectures.PoincareDuality.AcycLocal.idemDiesLocally_of_milnor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:33:04.231142+00:00
-- url     : https://prove2.me/theorems/919cad9f-a1ce-53e8-aca5-3f8dab469668
-- title:
--   Idempotents die locally if the Milnor ring is connected
-- statement:
--   Here $f:Y\to\operatorname{Spec}A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ and $a$ a geometric point of $Y$; `fib t g` is the fibre $Y\times_{\operatorname{Spec}A}\operatorname{Spec}K$ of $g$ over $t$. If `milnorRing` has no nontrivial idempotent, idempotents of the fibres die locally at $a$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale
variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
variable {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Y)

theorem WeilConjectures.PoincareDuality.AcycLocal.idemDiesLocally_of_milnor (h : MilnorConnected t f a) : IdemDiesLocally t f a := by sorry
