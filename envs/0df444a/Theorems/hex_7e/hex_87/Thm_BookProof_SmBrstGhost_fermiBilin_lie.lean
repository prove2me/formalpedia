-- Prove2me | Theorems.hex_7e.hex_87.Thm_BookProof_SmBrstGhost_fermiBilin_lie
-- name    : BookProof.SmBrstGhost.fermiBilin_lie
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:09:57.488809+00:00
-- url     : https://prove2.me/theorems/7e87e33c-0366-4ba7-951b-888e53e3fa06
-- title:
--   `BookProof.SmBrstGhost.fermiBilin_lie` (A B : Matrix (Fin N) (Fin N) ℂ) : (fermiBilin A : Module.End ℂ (FermiFock N)) * fermiBilin B - fermiBilin B * fermiBilin A = fermiBilin (A *
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmBrstGhost`.
--
--   `BookProof.SmBrstGhost.fermiBilin_lie` (A B : Matrix (Fin N) (Fin N) ℂ) : (fermiBilin A : Module.End ℂ (FermiFock N)) * fermiBilin B - fermiBilin B * fermiBilin A = fermiBilin (A * B - B * A)
--
--   Formalization note: Lean 4 identifier `BookProof.SmBrstGhost.fermiBilin_lie`.

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.fermiBilin_lie
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.NavierStokesFlow.FockOfFock
open BookProof.SmCar
open BookProof.SmBrstGhost



open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

variable {m : ℕ}
variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}
variable {N : ℕ}

theorem BookProof.SmBrstGhost.fermiBilin_lie (A B : Matrix (Fin N) (Fin N) ℂ) :
    (fermiBilin A : Module.End ℂ (FermiFock N)) * fermiBilin B
        - fermiBilin B * fermiBilin A
      = fermiBilin (A * B - B * A) := by sorry
