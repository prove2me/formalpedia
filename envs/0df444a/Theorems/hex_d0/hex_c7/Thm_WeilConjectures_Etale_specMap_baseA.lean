-- Prove2me | Theorems.hex_d0.hex_c7.Thm_WeilConjectures_Etale_specMap_baseA
-- name    : WeilConjectures.Etale.specMap_baseA
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:33:04.298369+00:00
-- url     : https://prove2.me/theorems/d0c7173a-85f2-5e98-9894-9ca8d1d0d0ab
-- title:
--   $\operatorname{Spec}$ of the map $A\to\mathcal O^{sh}_{X,a}$
-- statement:
--   $\operatorname{Spec}$ of the ring map $A\to\mathcal O^{sh}_{X,a}$ (Lean `baseA f a`) is the canonical map $\operatorname{Spec}\mathcal O^{sh}_{X,a}\to X$ followed by $f$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal
variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

theorem WeilConjectures.Etale.specMap_baseA : Spec.map (baseA f a) = ShStalk.tc a ≫ f := by sorry
