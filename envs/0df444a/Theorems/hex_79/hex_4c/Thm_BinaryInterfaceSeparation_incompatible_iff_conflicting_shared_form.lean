-- Prove2me | Theorems.hex_79.hex_4c.Thm_BinaryInterfaceSeparation_incompatible_iff_conflicting_shared_form
-- name    : BinaryInterfaceSeparation.incompatible_iff_conflicting_shared_form
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:21:29.338072+00:00
-- url     : https://prove2.me/theorems/794c702b-13f0-5ec6-90a3-b809dbc6cb48
-- title:
--   Incompatibility of two binary affine modules has a one-form interface certificate
-- statement:
--   Over the binary field consider two individually solvable affine systems $Ax+Bu=a$ and $Cx+Dv=b$, with shared $x$ and independent private variables $u,v$. They have no common feasible $x$ if and only if a nonzero linear form in the shared variables is forced to different binary values on the two sides. No bounds on sizes of arbitrary proof systems are asserted.
-- source:
--   Formalized research result, inventory entry P06-09.

import Definitions.hex_f6.hex_3b.Def_B66P0609
open BinaryInterfaceSeparation

theorem BinaryInterfaceSeparation.incompatible_iff_conflicting_shared_form {X U V Y Z : Type} [AddCommGroup X] [AddCommGroup U] [AddCommGroup V] [AddCommGroup Y] [AddCommGroup Z] [Module BinaryInterfaceSeparation.K X] [Module BinaryInterfaceSeparation.K U] [Module BinaryInterfaceSeparation.K V] [Module BinaryInterfaceSeparation.K Y] [Module BinaryInterfaceSeparation.K Z] (A : X →ₗ[BinaryInterfaceSeparation.K] Y) (B : U →ₗ[BinaryInterfaceSeparation.K] Y) (C : X →ₗ[BinaryInterfaceSeparation.K] Z) (D : V →ₗ[BinaryInterfaceSeparation.K] Z) (a : Y) (b : Z) (ha : ∃ x, BinaryInterfaceSeparation.allows A B a x) (hb : ∃ x, BinaryInterfaceSeparation.allows C D b x) : (¬ ∃ x, BinaryInterfaceSeparation.allows A B a x ∧ BinaryInterfaceSeparation.allows C D b x) ↔ ∃ (f : X →ₗ[BinaryInterfaceSeparation.K] BinaryInterfaceSeparation.K) (i j : BinaryInterfaceSeparation.K), f ≠ 0 ∧ i ≠ j ∧ (∀ x, BinaryInterfaceSeparation.allows A B a x → f x = i) ∧ (∀ x, BinaryInterfaceSeparation.allows C D b x → f x = j) := by sorry
