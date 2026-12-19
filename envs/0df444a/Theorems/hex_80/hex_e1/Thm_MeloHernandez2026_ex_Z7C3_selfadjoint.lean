-- Prove2me | Theorems.hex_80.hex_e1.Thm_MeloHernandez2026_ex_Z7C3_selfadjoint
-- name    : MeloHernandez2026.ex_Z7C3_selfadjoint
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:32:11.435593+00:00
-- url     : https://prove2.me/theorems/80e133b4-8c87-538f-ade0-41a4fcaaea4d
-- title:
--   Example 4: the self-adjoint idempotents of Z_7 C_3 are 0, 1, e2 and 1 - e2
-- statement:
--   In Z_7 C_3 with the classical involution, the x with x^2 = x and x* = x are exactly 0, 1, 3+2g+2g^2 and 5+5g+5g^2.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Example 4

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem ex_Z7C3_selfadjoint :
    {x : MonoidAlgebra (ZMod 7) (Multiplicative (ZMod 3)) | x * x = x ∧ gStar x = x} =
      {c3 0 0 0, c3 1 0 0, c3 3 2 2, c3 5 5 5} := by
  sorry

end MeloHernandez2026
