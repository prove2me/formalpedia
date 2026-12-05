-- Prove2me | Theorems.hex_7f.hex_ba.Thm_WeilConjectures_Etale_nontrivial_field_tensor
-- name    : WeilConjectures.Etale.nontrivial_field_tensor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:02.282721+00:00
-- url     : https://prove2.me/theorems/7fba28cf-00f2-5cd4-8eff-c7de890d6d69
-- title:
--   The fibre of a finite flat algebra at a field is nonzero
-- statement:
--   Let $E$ be a domain, finite and flat over a domain $B_F$, and $B_F\to F_d$ a map to a field. Then $F_d\otimes_{B_F}E\neq0$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors

theorem WeilConjectures.Etale.nontrivial_field_tensor (BF E Fd : Type) [CommRing BF] [IsDomain BF] [CommRing E]
    [IsDomain E] [Algebra BF E] [Module.Finite BF E] [Module.Flat BF E] [Field Fd] [Algebra BF Fd] :
    Nontrivial (Fd ⊗[BF] E) := by sorry
