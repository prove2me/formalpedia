-- Prove2me | Theorems.hex_74.hex_57.Thm_MeloHernandez2026_thm_main
-- name    : MeloHernandez2026.thm_main
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:05:23.009711+00:00
-- url     : https://prove2.me/theorems/74574dea-4330-567b-952c-a7d3e8f2cc9c
-- title:
--   Theorem 1: for a left ideal I of an involutive inner product algebra, A = I (+) I-perp if and only if I = Ae for a self-adjoint idempotent e
-- statement:
--   Let (A, *, <,>) be an involutive inner product R-algebra and I a left ideal of A. Then A = I (+) I-perp if and only if there is e in A with e^2 = e = e* and I = Ae.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Theorem 1 (thm main)

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem thm_main {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) (I : Submodule A A) :
    IsDirectSum (I : Set A) (perp B (I : Set A)) ↔
      ∃ e : A, e * e = e ∧ s e = e ∧ (I : Set A) = leftMul e := by
  sorry

end MeloHernandez2026
