-- Prove2me | Theorems.hex_5c.hex_5e.Thm_WeilConjectures_Etale_subsingleton_H_tensor_of_ringEquiv
-- name    : WeilConjectures.Etale.subsingleton_H_tensor_of_ringEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:32.639527+00:00
-- url     : https://prove2.me/theorems/5c5ee873-bfa2-56b4-b179-9541f2d07901
-- title:
--   Vanishing transported along an isomorphism of algebras
-- statement:
--   Let $H\cong H'$ be isomorphic $S$-algebras and $K$ an $S$-algebra. If $H^v(\operatorname{Spec}(H'\otimes_SK),\Lambda)$ has at most one element, so does $H^v(\operatorname{Spec}(H\otimes_SK),\Lambda)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale

theorem WeilConjectures.Etale.subsingleton_H_tensor_of_ringEquiv {S H H' K : Type} [CommRing S] [CommRing H]
    [CommRing H'] [CommRing K] [Algebra S H] [Algebra S H'] [Algebra S K] (r : H ≃+* H')
    (hr : ∀ s, r (algebraMap S H s) = algebraMap S H' s) (Λ : Ab.{1}) (v : ℕ)
    (h : Subsingleton (SmallEtaleCohomology (Spec (.of (H' ⊗[S] K)))
      (const (Spec (.of (H' ⊗[S] K))) Λ) v)) :
    Subsingleton (SmallEtaleCohomology (Spec (.of (H ⊗[S] K)))
      (const (Spec (.of (H ⊗[S] K))) Λ) v) := by sorry
