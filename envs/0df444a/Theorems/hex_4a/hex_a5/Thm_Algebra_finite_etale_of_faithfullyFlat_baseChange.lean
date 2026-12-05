-- Prove2me | Theorems.hex_4a.hex_a5.Thm_Algebra_finite_etale_of_faithfullyFlat_baseChange
-- name    : Algebra.finite_etale_of_faithfullyFlat_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:02.377362+00:00
-- url     : https://prove2.me/theorems/4aa5d293-6ded-5b1c-bbf7-fcd3f45712b4
-- title:
--   Finite étaleness descends along faithfully flat maps
-- statement:
--   Let $S$ be faithfully flat over $R$ and $B$ an $R$-algebra with $S\otimes_RB$ finite étale over $S$. Then $B$ is finite étale over $R$.
-- source:
--   Stacks Project, chapter Descent (chapter PDF compiled 2026-07-14), Lemmas 23.25 (tag 02LA) and 23.31 (tag 02VN), p. 59–60. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u v w
open TensorProduct

theorem Algebra.finite_etale_of_faithfullyFlat_baseChange
    (R : Type u) (B : Type v) (S : Type w)
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
    [Module.FaithfullyFlat R S] [Module.Finite S (S ⊗[R] B)]
    [Algebra.Etale S (S ⊗[R] B)] :
    Module.Finite R B ∧ Algebra.Etale R B := by sorry
