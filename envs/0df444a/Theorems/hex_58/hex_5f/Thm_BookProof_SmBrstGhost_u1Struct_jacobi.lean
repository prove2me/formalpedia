-- Prove2me | Theorems.hex_58.hex_5f.Thm_BookProof_SmBrstGhost_u1Struct_jacobi
-- name    : BookProof.SmBrstGhost.u1Struct_jacobi
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:08:09.984622+00:00
-- url     : https://prove2.me/theorems/585f4fbc-a3c1-4d42-b25a-a81676cfad3f
-- title:
--   `BookProof.SmBrstGhost.u1Struct_jacobi` (a b c h : Fin 1) : ∑ e, (u1Struct a b e * u1Struct e c h + u1Struct b c e * u1Struct e a h + u1Struct c a e * u1Struct e b h) = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmBrstGhost`.
--
--   `BookProof.SmBrstGhost.u1Struct_jacobi` (a b c h : Fin 1) : ∑ e, (u1Struct a b e * u1Struct e c h + u1Struct b c e * u1Struct e a h + u1Struct c a e * u1Struct e b h) = 0
--
--   Formalization note: Lean 4 identifier `BookProof.SmBrstGhost.u1Struct_jacobi`.

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.u1Struct_jacobi
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
open BookProof.SmBrstGhost



open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

theorem BookProof.SmBrstGhost.u1Struct_jacobi (a b c h : Fin 1) :
    ∑ e, (u1Struct a b e * u1Struct e c h + u1Struct b c e * u1Struct e a h
      + u1Struct c a e * u1Struct e b h) = 0 := by sorry
