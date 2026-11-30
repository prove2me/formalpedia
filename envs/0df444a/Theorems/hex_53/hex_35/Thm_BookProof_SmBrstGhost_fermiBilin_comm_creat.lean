-- Prove2me | Theorems.hex_53.hex_35.Thm_BookProof_SmBrstGhost_fermiBilin_comm_creat
-- name    : BookProof.SmBrstGhost.fermiBilin_comm_creat
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T13:00:38.183653+00:00
-- url     : https://prove2.me/theorems/5335aba0-c8a6-4909-8f51-c4c30a1afd52
-- title:
--   `BookProof.SmBrstGhost.fermiBilin_comm_creat` {A : Matrix (Fin N) (Fin N) ℂ} {k : Fin N} (hcol : ∀ i, A i k = 0) : (fermiBilin A : Module.End ℂ (FermiFock N)) * creat k = creat k *
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmBrstGhost`.
--
--   `BookProof.SmBrstGhost.fermiBilin_comm_creat` {A : Matrix (Fin N) (Fin N) ℂ} {k : Fin N} (hcol : ∀ i, A i k = 0) : (fermiBilin A : Module.End ℂ (FermiFock N)) * creat k = creat k * fermiBilin A
--
--   Formalization note: Lean 4 identifier `BookProof.SmBrstGhost.fermiBilin_comm_creat`.

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.fermiBilin_comm_creat
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmCar
open BookProof.SmBrstGhost



open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

variable {m : ℕ}
variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}
variable {N : ℕ}

theorem BookProof.SmBrstGhost.fermiBilin_comm_creat {A : Matrix (Fin N) (Fin N) ℂ} {k : Fin N}
    (hcol : ∀ i, A i k = 0) :
    (fermiBilin A : Module.End ℂ (FermiFock N)) * creat k
      = creat k * fermiBilin A := by sorry
