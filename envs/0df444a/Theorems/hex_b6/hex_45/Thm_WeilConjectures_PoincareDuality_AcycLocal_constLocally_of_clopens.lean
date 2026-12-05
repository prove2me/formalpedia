-- Prove2me | Theorems.hex_b6.hex_45.Thm_WeilConjectures_PoincareDuality_AcycLocal_constLocally_of_clopens
-- name    : WeilConjectures.PoincareDuality.AcycLocal.constLocally_of_clopens
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:33:04.110176+00:00
-- url     : https://prove2.me/theorems/b6454578-e4c2-5d56-a8c7-9224491eb4c8
-- title:
--   Degree-zero classes become constant if clopens die
-- statement:
--   Here $f:Y\to\operatorname{Spec}A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ and $a$ a geometric point of $Y$; `fib t g` is the fibre $Y\times_{\operatorname{Spec}A}\operatorname{Spec}K$ of $g$ over $t$. For finite $\Lambda$, if clopen subsets of the fibres die locally at $a$, every class in $H^0$ of a fibre with coefficients $\Lambda$ becomes constant on a smaller neighbourhood.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)
  (Λ : Ab.{1})

theorem WeilConjectures.PoincareDuality.AcycLocal.constLocally_of_clopens [Finite (ToType Λ)] (h : ClopensDieLocally t f a) :
    ConstLocally t f a Λ := by sorry
