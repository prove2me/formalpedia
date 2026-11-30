-- Prove2me | Theorems.hex_94.hex_fe.Thm_BookProof_SmDiracSpinor_diracOneParticle_hermitian
-- name    : BookProof.SmDiracSpinor.diracOneParticle_hermitian
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:28:46.45992+00:00
-- url     : https://prove2.me/theorems/94fecd2c-857f-456d-803f-1e40767ba339
-- title:
--   `BookProof.SmDiracSpinor.diracOneParticle_hermitian` : (diracOneParticle k m1 m2).conjTranspose = diracOneParticle k m1 m2
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmDiracSpinor`.
--
--   `BookProof.SmDiracSpinor.diracOneParticle_hermitian` : (diracOneParticle k m1 m2).conjTranspose = diracOneParticle k m1 m2
--
--   Formalization note: Lean 4 identifier `BookProof.SmDiracSpinor.diracOneParticle_hermitian`.

-- Generated from ChapterSmDiracSpinor.lean — theorem BookProof.SmDiracSpinor.diracOneParticle_hermitian
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
import Definitions.hex_4b.hex_28.Def_ChapterSmDiracYukawa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_1d.hex_45.Def_ChapterSmDiracSpinor
import Definitions.hex_b9.hex_b6.Def_ChapterCPTHamiltonian
open BookProof.ChapterCPTHamiltonian
open BookProof.SmDiracSpinor



open Matrix
open BookProof.ChapterCPTHamiltonian BookProof.SmCar BookProof.SmDiracYukawa
open BookProof.FarisLavine

noncomputable section

variable {k : Fin 3 → ℝ} {m1 m2 : ℝ}

theorem BookProof.SmDiracSpinor.diracOneParticle_hermitian :
    (diracOneParticle k m1 m2).conjTranspose = diracOneParticle k m1 m2 := by sorry
