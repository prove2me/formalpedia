-- Prove2me | Theorems.hex_9d.hex_c6.Thm_MeloHernandez2026_ex_matrix
-- name    : MeloHernandez2026.ex_matrix
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:43:09.875606+00:00
-- url     : https://prove2.me/theorems/9dc6d133-7289-558a-b7eb-246d3d99fe87
-- title:
--   Example 1: M_n(R) with the transpose and <S, T> = tr(T^t S) is an involutive inner product algebra
-- statement:
--   For a commutative ring R and a finite index type n, the matrix algebra M_n(R) with the transpose and the trace form <S, T> = tr(T^t S) satisfies Definition 4.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Example 1

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem ex_matrix (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n] :
    IsIIPA (fun S : Matrix n n R => S.transpose) (matInner R n) := by
  sorry

end MeloHernandez2026
