-- Prove2me | Theorems.hex_58.hex_ed.Thm_WeilConjectures_Etale_specMap_baseK
-- name    : WeilConjectures.Etale.specMap_baseK
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:32:19.835127+00:00
-- url     : https://prove2.me/theorems/58ed66fb-f753-58cf-885f-d4bb73d8df5a
-- title:
--   $\operatorname{Spec}$ of the map $A\to K$
-- statement:
--   $\operatorname{Spec}$ of the ring map $A\to K$ induced by $t$ (Lean `baseK t`) is $t$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
open WeilConjectures.PoincareDuality.AcycLocal
variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

theorem WeilConjectures.Etale.specMap_baseK : Spec.map (baseK t) = t := by sorry
