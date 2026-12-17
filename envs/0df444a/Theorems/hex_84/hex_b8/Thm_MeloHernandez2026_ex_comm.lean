-- Prove2me | Theorems.hex_84.hex_b8.Thm_MeloHernandez2026_ex_comm
-- name    : MeloHernandez2026.ex_comm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:45:19.385642+00:00
-- url     : https://prove2.me/theorems/84b8ec3b-41c9-5480-b24c-93344e348afe
-- title:
--   Example 3: a commutative inner product algebra with the identity involution is an involutive inner product algebra
-- statement:
--   If A is commutative and B is an inner product satisfying (4), then (A, id, B) satisfies Definition 4.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Example 3

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem ex_comm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (B : LinearMap.BilinForm R A) (hB : IsInnerProductAlgebra B) :
    IsIIPA (fun x : A => x) B := by
  sorry

end MeloHernandez2026
