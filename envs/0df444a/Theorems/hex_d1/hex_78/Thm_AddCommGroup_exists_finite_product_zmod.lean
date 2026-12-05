-- Prove2me | Theorems.hex_d1.hex_78.Thm_AddCommGroup_exists_finite_product_zmod
-- name    : AddCommGroup.exists_finite_product_zmod
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:02:49.148321+00:00
-- url     : https://prove2.me/theorems/d1788c16-5493-5d6a-a97a-7afebe8f1a6a
-- title:
--   A finite abelian group is a finite product of cyclic groups
-- statement:
--   Every finite abelian group $G$ is isomorphic to a product $\prod_{i\in\iota}\mathbb Z/n_i$ over a finite index type $\iota$, with $n_i>1$ for all $i$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §5, the case of an affine smooth curve (Kummer sequence, finiteness of $H^q(X,\mu_n)$, vanishing for $q>1$), p. 56 (PDF p. 72). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem AddCommGroup.exists_finite_product_zmod
    (G : Type u) [AddCommGroup G] [Finite G] :
    ∃ (iota : Type) (_ : Fintype iota) (n : iota → ℕ),
      (∀ i, 1 < n i) ∧ Nonempty (G ≃+ ((i : iota) → ZMod (n i))) := by sorry
