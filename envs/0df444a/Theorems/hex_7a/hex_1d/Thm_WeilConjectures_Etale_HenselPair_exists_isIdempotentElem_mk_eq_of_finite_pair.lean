-- Prove2me | Theorems.hex_7a.hex_1d.Thm_WeilConjectures_Etale_HenselPair_exists_isIdempotentElem_mk_eq_of_finite_pair
-- name    : WeilConjectures.Etale.HenselPair.exists_isIdempotentElem_mk_eq_of_finite_pair
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:40:54.996506+00:00
-- url     : https://prove2.me/theorems/7a1d6bd3-6f46-55e5-a5ac-df96a8d7b7d3
-- title:
--   Idempotents lift along $B\to B/IB$ for a finite algebra over a henselian pair
-- statement:
--   Let $(A,I)$ be a henselian pair and $B$ a finite $A$-algebra. Every idempotent of $B/IB$ is the image of an idempotent of $B$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial TensorProduct
universe u v
variable {A : Type u} [CommRing A]
variable {B : Type v} [CommRing B] [Algebra A B]

theorem WeilConjectures.Etale.HenselPair.exists_isIdempotentElem_mk_eq_of_finite_pair (I : Ideal A) [HenselianRing A I]
    [Module.Finite A B] {ē : B ⧸ I.map (algebraMap A B)} (hē : IsIdempotentElem ē) :
    ∃ e : B, IsIdempotentElem e ∧ Ideal.Quotient.mk _ e = ē := by sorry
