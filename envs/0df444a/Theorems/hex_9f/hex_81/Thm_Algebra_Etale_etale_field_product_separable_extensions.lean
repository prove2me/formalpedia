-- Prove2me | Theorems.hex_9f.hex_81.Thm_Algebra_Etale_etale_field_product_separable_extensions
-- name    : Algebra.Etale.etale_field_product_separable_extensions
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:02:49.692282+00:00
-- url     : https://prove2.me/theorems/9f81046a-a948-5fc6-a730-5e727f9d4760
-- title:
--   Étale algebras over a field are finite products of finite separable extensions
-- statement:
--   A $K$-algebra $A$ is étale if and only if $A\cong\prod_{i\in I}A_i$ for a finite family of fields $A_i$, each finite and separable over $K$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.4 (tag 00U3), p. 384. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u v

theorem Algebra.Etale.etale_field_product_separable_extensions
    (K : Type v) (A : Type u) [Field K] [CommRing A] [Algebra K A] :
    Algebra.Etale K A ↔
      ∃ (I : Type u) (_ : Finite I) (Ai : I → Type u) (_ : ∀ i, Field (Ai i))
        (_ : ∀ i, Algebra K (Ai i)) (_ : A ≃ₐ[K] Π i, Ai i),
        ∀ i, Module.Finite K (Ai i) ∧ Algebra.IsSeparable K (Ai i) := by sorry
