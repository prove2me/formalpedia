-- Prove2me | Theorems.hex_b9.hex_ee.Thm_BookProof_SmGaugeConnection_sum_kronecker_right
-- name    : BookProof.SmGaugeConnection.sum_kronecker_right
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:55:04.000035+00:00
-- url     : https://prove2.me/theorems/b9ee77b0-507a-4272-91b5-7b69e17a06a9
-- title:
--   `BookProof.SmGaugeConnection.sum_kronecker_right` {n : ℕ} (F : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) : (∑ j : Fin 3, F j) ⊗ₖ B = ∑ j : Fin 3, (F j) ⊗ₖ B
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmGaugeConnection`.
--
--   `BookProof.SmGaugeConnection.sum_kronecker_right` {n : ℕ} (F : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) : (∑ j : Fin 3, F j) ⊗ₖ B = ∑ j : Fin 3, (F j) ⊗ₖ B
--
--   Formalization note: Lean 4 identifier `BookProof.SmGaugeConnection.sum_kronecker_right`.

-- Generated from ChapterSmGaugeConnection.lean — theorem BookProof.SmGaugeConnection.sum_kronecker_right
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Definitions.hex_b9.hex_b6.Def_ChapterCPTHamiltonian
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
import Definitions.hex_4b.hex_28.Def_ChapterSmDiracYukawa
import Definitions.hex_1d.hex_45.Def_ChapterSmDiracSpinor
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_53.hex_7e.Def_ChapterSmGaugeConnection
open BookProof.SmGaugeConnection



open Matrix Kronecker
open BookProof.YangMillsSU3 BookProof.ChapterCPTHamiltonian BookProof.SmCar
open BookProof.SmDiracYukawa BookProof.SmDiracSpinor BookProof.FarisLavine

noncomputable section

variable {N d : ℕ}

theorem BookProof.SmGaugeConnection.sum_kronecker_right {n : ℕ} (F : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) : (∑ j : Fin 3, F j) ⊗ₖ B = ∑ j : Fin 3, (F j) ⊗ₖ B := by sorry
