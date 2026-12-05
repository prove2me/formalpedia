-- Prove2me | Theorems.hex_c5.hex_22.Thm_WeilConjectures_PoincareDuality_AcycLocal_tensorRight_injective
-- name    : WeilConjectures.PoincareDuality.AcycLocal.tensorRight_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:22:53.971135+00:00
-- url     : https://prove2.me/theorems/c5228a0e-6fda-4dba-95f9-2cd9bee7456b
-- title:
--   Tensoring with a field extension is injective
-- statement:
--   For a field extension $K\subset K_1$, the map $B\otimes_AK\to B\otimes_AK_1$ is injective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_55.Def_WeilConjectures_PoincareDuality_AcycLocalReduce

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial IsLocalRing
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.Etale.Henselization
variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B] {K : Type} [Field K]
  (φ : A →+* K) (K₁ : Type) [Field K₁] [Algebra K K₁]

theorem WeilConjectures.PoincareDuality.AcycLocal.tensorRight_injective : Function.Injective (tensorRight B φ K₁) := by sorry
