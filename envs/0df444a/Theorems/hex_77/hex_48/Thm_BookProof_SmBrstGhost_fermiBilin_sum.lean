-- Prove2me | Theorems.hex_77.hex_48.Thm_BookProof_SmBrstGhost_fermiBilin_sum
-- name    : BookProof.SmBrstGhost.fermiBilin_sum
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T17:47:59.679652+00:00
-- url     : https://prove2.me/theorems/77482c4c-8269-470f-a65d-078fee1c1797
-- title:
--   `BookProof.SmBrstGhost.fermiBilin_sum` {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin N) (Fin N) ℂ) : (fermiBilin (∑ t ∈ s, M t) : Module.End ℂ (FermiFock N)) = ∑ t ∈ s, fermiBili
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmBrstGhost`.
--
--   `BookProof.SmBrstGhost.fermiBilin_sum` {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin N) (Fin N) ℂ) : (fermiBilin (∑ t ∈ s, M t) : Module.End ℂ (FermiFock N)) = ∑ t ∈ s, fermiBilin (M t)
--
--   Formalization note: Lean 4 identifier `BookProof.SmBrstGhost.fermiBilin_sum`.

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.fermiBilin_sum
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

theorem BookProof.SmBrstGhost.fermiBilin_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin N) (Fin N) ℂ) :
    (fermiBilin (∑ t ∈ s, M t) : Module.End ℂ (FermiFock N))
      = ∑ t ∈ s, fermiBilin (M t) := by sorry
