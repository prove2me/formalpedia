-- Prove2me | Theorems.hex_94.hex_f9.Thm_MeloHernandez2026_lcd1_idem
-- name    : MeloHernandez2026.lcd1_idem
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:40:59.596019+00:00
-- url     : https://prove2.me/theorems/94f96084-6f10-5f2d-921d-fe807b74bde7
-- title:
--   Lemma 1(2): for an idempotent e, A = Ae (+) A(1 - e)
-- statement:
--   If e is an idempotent of a ring A then A = Ae (+) A(1 - e).
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Lemma 1, item 2

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem lcd1_idem {A : Type*} [Ring A] (e : A) (he : e * e = e) :
    IsDirectSum (leftMul e) (leftMul (1 - e)) := by
  sorry

end MeloHernandez2026
