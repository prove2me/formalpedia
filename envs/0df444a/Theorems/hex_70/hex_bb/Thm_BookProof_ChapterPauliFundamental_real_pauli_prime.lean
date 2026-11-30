-- Prove2me | Theorems.hex_70.hex_bb.Thm_BookProof_ChapterPauliFundamental_real_pauli_prime
-- name    : BookProof.ChapterPauliFundamental.real_pauli_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T09:30:45.825881+00:00
-- url     : https://prove2.me/theorems/70bb06de-a23c-43c0-86c7-c5c9856c5555
-- title:
--   BookProof.ChapterPauliFundamental.real_pauli'
-- statement:
--   BookProof.ChapterPauliFundamental.real_pauli'

-- Generated from ChapterPauliFundamental.lean — theorem BookProof.ChapterPauliFundamental.real_pauli'
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_96.hex_28.Def_ChapterGammaCommutant
import Mathlib
import Definitions.hex_d9.hex_a6.Def_ChapterPauliFundamental
import Definitions.hex_c3.hex_e8.Def_ChapterA3b
open BookProof.ChapterPauliFundamental


open Matrix Finset


open BookProof.ChapterA3 BookProof.ChapterGammaCommutant

variable {A : Fin 4 → M4}

theorem BookProof.ChapterPauliFundamental.real_pauli_prime (α β : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hα : IsCliffordR α) (hβ : IsCliffordR β) :
    ∃ S : Matrix (Fin 4) (Fin 4) ℝ, |S.det| = 1 ∧ (∀ μ, β μ = S * α μ * S⁻¹) ∧
      (∀ S' : Matrix (Fin 4) (Fin 4) ℝ, |S'.det| = 1 → (∀ μ, β μ = S' * α μ * S'⁻¹) →
        S' = S ∨ S' = -S) := by sorry
