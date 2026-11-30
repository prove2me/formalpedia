-- Prove2me | Theorems.hex_89.hex_82.Thm_MarkovScattering_ClockedTrace_determinant
-- name    : MarkovScattering.ClockedTrace.determinant
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:27:24.161754+00:00
-- url     : https://prove2.me/theorems/89823151-6c7e-5a19-8956-9000a4adca0e
-- title:
--   Clocked stochastic trace factors the block determinant
-- statement:
--   Split a finite matrix into hidden and visible blocks over a commutative ring. At a counting parameter for which the hidden resolvent exists, the determinant of the full resolvent denominator equals its hidden determinant times the visible determinant after the direct transition and every hidden excursion have been incorporated algebraically.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/0acd4c63359c500d2f4025db16610e1507165367/MarkovScattering/ClockedTraceDet.lean#L5-L18

import Mathlib.LinearAlgebra.Matrix.SchurComplement

theorem MarkovScattering.ClockedTrace.determinant
    {H V R : Type*} [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V] [CommRing R]
    (z : R) (hh : Matrix H H R) (hv : Matrix H V R) (vh : Matrix V H R) (vv : Matrix V V R)
    [Invertible (1 - z • hh)] :
    (1 - z • Matrix.fromBlocks hh hv vh vv).det =
      (1 - z • hh).det *
      (1 - (z • vv + (z * z) • (vh * ⅟(1 - z • hh) * hv))).det := by sorry
