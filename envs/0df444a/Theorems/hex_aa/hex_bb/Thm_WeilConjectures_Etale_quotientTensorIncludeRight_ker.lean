-- Prove2me | Theorems.hex_aa.hex_bb.Thm_WeilConjectures_Etale_quotientTensorIncludeRight_ker
-- name    : WeilConjectures.Etale.quotientTensorIncludeRight_ker
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:40:19.805138+00:00
-- url     : https://prove2.me/theorems/aabb727a-fdcd-4314-b013-e6c59daf75ce
-- title:
--   The kernel of $B\to(A/I)\otimes_A B$ is the extended ideal $IB$
-- statement:
--   Let $A\to B$ be a map of commutative rings and $I\subseteq A$ an ideal. The kernel of $B\to(A/I)\otimes_AB$, $b\mapsto1\otimes b$, is the extension $IB$ of $I$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Set Topology
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A]

theorem WeilConjectures.Etale.quotientTensorIncludeRight_ker
    {B : Type u} [CommRing B] [Algebra A B] (I : Ideal A) :
    RingHom.ker (Algebra.TensorProduct.includeRight.toRingHom :
      B →+* (A ⧸ I) ⊗[A] B) = I.map (algebraMap A B) := by sorry
