-- Prove2me | Theorems.hex_b4.hex_30.Thm_BookProof_SmBrstGhost_fermiBilin_mul4
-- name    : BookProof.SmBrstGhost.fermiBilin_mul4
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T12:59:39.078093+00:00
-- url     : https://prove2.me/theorems/b43027da-8596-408a-8e08-25e83663b4fe
-- title:
--   `BookProof.SmBrstGhost.fermiBilin_mul4` (M P : Matrix (Fin N) (Fin N) ℂ) : (fermiBilin M : Module.End ℂ (FermiFock N)) * fermiBilin P = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l :
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmBrstGhost`.
--
--   `BookProof.SmBrstGhost.fermiBilin_mul4` (M P : Matrix (Fin N) (Fin N) ℂ) : (fermiBilin M : Module.End ℂ (FermiFock N)) * fermiBilin P = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, (M i j * P k l) • ((creat i * annih j) * (creat k * annih l))
--
--   Formalization note: Lean 4 identifier `BookProof.SmBrstGhost.fermiBilin_mul4`.

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.fermiBilin_mul4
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

theorem BookProof.SmBrstGhost.fermiBilin_mul4 (M P : Matrix (Fin N) (Fin N) ℂ) :
    (fermiBilin M : Module.End ℂ (FermiFock N)) * fermiBilin P
      = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (M i j * P k l) • ((creat i * annih j) * (creat k * annih l)) := by sorry
