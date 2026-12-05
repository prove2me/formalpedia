-- Prove2me | Theorems.hex_9c.hex_b1.Thm_NLabAdjunction_hom_equiv_to_unit_counit
-- name    : NLabAdjunction.hom_equiv_to_unit_counit
-- status  : Proved
-- author  : @LG
-- created : 2026-12-05T11:31:56.2538+00:00
-- url     : https://prove2.me/theorems/9cb17df7-990c-54e0-8847-ab87b7de2bd0
-- title:
--   Hom-set equivalence yields unit and counit
-- statement:
--   For any categories $C,D$ and functors $F:C\to D$, $G:D\to C$, the existence of a family of equivalences $D(FX,Y)\simeq C(X,GY)$ natural in both variables implies the existence of a unit and counit natural transformation satisfying the two triangle identities.
-- source:
--   https://ncatlab.org/nlab/show/adjoint+functor, Proposition 2.4; see also https://ncatlab.org/nlab/show/triangle+identities

import Mathlib.CategoryTheory.Adjunction.Basic
set_option autoImplicit false
open CategoryTheory
universe u₁ v₁ u₂ v₂

namespace NLabAdjunction
theorem hom_equiv_to_unit_counit {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (G : D ⥤ C) : Nonempty (Adjunction.CoreHomEquiv F G) → Nonempty (Adjunction.CoreUnitCounit F G) := by sorry
end NLabAdjunction
