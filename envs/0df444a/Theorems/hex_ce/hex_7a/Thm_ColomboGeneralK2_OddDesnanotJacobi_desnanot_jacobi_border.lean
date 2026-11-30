-- Prove2me | Theorems.hex_ce.hex_7a.Thm_ColomboGeneralK2_OddDesnanotJacobi_desnanot_jacobi_border
-- name    : ColomboGeneralK2.OddDesnanotJacobi.desnanot_jacobi_border
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:38.465118+00:00
-- url     : https://prove2.me/theorems/ce7a8280-8dcd-4905-9f23-3b9f88e277b8
-- title:
--   Odd Desnanot Jacobi: desnanot jacobi border
-- statement:
--   The four bordered determinants satisfy Desnanot--Jacobi, at every middle
--   dimension.  The order of the cross term is explicit: top-right times
--   bottom-left is subtracted.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDesnanotJacobi.lean#L34-L72
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDesnanotJacobi.lean#L34-L72

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddDesnanotJacobi
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddDesnanotJacobi.desnanot_jacobi_border {n : Nat}
    (A : Matrix (Fin 2) (Fin 2) R)
    (B : Matrix (Fin 2) (Fin n) R)
    (C : Matrix (Fin n) (Fin 2) R)
    (D : Matrix (Fin n) (Fin n) R) [Invertible D] :
    (Matrix.fromBlocks A B C D).det * D.det =
      (border (A 0 0) (B 0) (fun i => C i 0) D).det *
          (border (A 1 1) (B 1) (fun i => C i 1) D).det -
        (border (A 0 1) (B 0) (fun i => C i 1) D).det *
          (border (A 1 0) (B 1) (fun i => C i 0) D).det := by sorry
