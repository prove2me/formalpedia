-- Prove2me | Theorems.hex_62.hex_11.Thm_BookProof_SmBrstGhost_creat_annih_commutator
-- name    : BookProof.SmBrstGhost.creat_annih_commutator
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T12:59:46.387993+00:00
-- url     : https://prove2.me/theorems/6211046c-1c21-44f9-a1bf-d4bc21b0aad7
-- title:
--   `BookProof.SmBrstGhost.creat_annih_commutator` (i j k l : Fin N) : (creat i * annih j : Module.End ℂ (FermiFock N)) * (creat k * annih l) - (creat k * annih l) * (creat i * annih j
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmBrstGhost`.
--
--   `BookProof.SmBrstGhost.creat_annih_commutator` (i j k l : Fin N) : (creat i * annih j : Module.End ℂ (FermiFock N)) * (creat k * annih l) - (creat k * annih l) * (creat i * annih j) = (if j = k then (creat i * annih l : Module.End ℂ (FermiFock N)) else 0) - (if l = i then (creat k * annih j : Module.End ℂ (FermiFock N)) else 0)
--
--   Formalization note: Lean 4 identifier `BookProof.SmBrstGhost.creat_annih_commutator`.

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.creat_annih_commutator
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

theorem BookProof.SmBrstGhost.creat_annih_commutator (i j k l : Fin N) :
    (creat i * annih j : Module.End ℂ (FermiFock N)) * (creat k * annih l)
        - (creat k * annih l) * (creat i * annih j)
      = (if j = k then (creat i * annih l : Module.End ℂ (FermiFock N)) else 0)
        - (if l = i then (creat k * annih j : Module.End ℂ (FermiFock N)) else 0) := by sorry
