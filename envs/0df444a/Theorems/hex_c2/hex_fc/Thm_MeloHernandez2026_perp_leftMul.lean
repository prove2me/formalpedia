-- Prove2me | Theorems.hex_c2.hex_fc.Thm_MeloHernandez2026_perp_leftMul
-- name    : MeloHernandez2026.perp_leftMul
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:54:48.610185+00:00
-- url     : https://prove2.me/theorems/c2fcfb8f-1bda-5fc9-bec6-c020a454276b
-- title:
--   Remark 1: if e is a self-adjoint idempotent then (Ae)-perp = A(1 - e)
-- statement:
--   In an involutive inner product algebra, if e^2 = e = e* then the dual of Ae is exactly A(1 - e).
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Remark 1

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem perp_leftMul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) (e : A) (he : e * e = e) (hse : s e = e) :
    perp B (leftMul e) = leftMul (1 - e) := by
  sorry

end MeloHernandez2026
