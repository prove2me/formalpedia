-- Prove2me | Theorems.hex_60.hex_17.Thm_MeloHernandez2026_cor_comm
-- name    : MeloHernandez2026.cor_comm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:04:17.677723+00:00
-- url     : https://prove2.me/theorems/60173d62-fd4c-54af-962c-d8efdd9aa789
-- title:
--   Corollary 1: in a commutative inner product algebra, A = I (+) I-perp if and only if I = Ae for an idempotent e
-- statement:
--   For a commutative algebra A with an inner product satisfying (4), a left ideal I satisfies A = I (+) I-perp if and only if I = Ae for some idempotent e.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Corollary 1

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem cor_comm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (B : LinearMap.BilinForm R A) (hB : IsInnerProductAlgebra B) (I : Submodule A A) :
    IsDirectSum (I : Set A) (perp B (I : Set A)) ↔
      ∃ e : A, e * e = e ∧ (I : Set A) = leftMul e := by
  sorry

end MeloHernandez2026
