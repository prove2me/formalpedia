-- Prove2me | Theorems.hex_89.hex_d8.Thm_BookProof_DirectSumEsa_fockCore_dense
-- name    : BookProof.DirectSumEsa.fockCore_dense
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T23:01:06.381981+00:00
-- url     : https://prove2.me/theorems/89d8e7e5-a6be-4482-82ca-fac0ba20f949
-- title:
--   `BookProof.DirectSumEsa.fockCore_dense` {w : ℝ → ℝ} (hw : Measurable w) : Dense ((fockCore w : Submodule ℂ fockSpace) : Set fockSpace)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDirectSumEsa`.
--
--   `BookProof.DirectSumEsa.fockCore_dense` {w : ℝ → ℝ} (hw : Measurable w) : Dense ((fockCore w : Submodule ℂ fockSpace) : Set fockSpace)
--
--   Formalization note: Lean 4 identifier `BookProof.DirectSumEsa.fockCore_dense`.

-- Generated from ChapterDirectSumEsa.lean — theorem BookProof.DirectSumEsa.fockCore_dense
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
open BookProof.NavierStokesFlow.FockContinuum
open BookProof.DirectSumEsa


open scoped ENNReal


open BookProof.FarisLavine

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]

variable {D : ∀ i, Submodule ℂ (G i)}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.DirectSumEsa.fockCore_dense {w : ℝ → ℝ} (hw : Measurable w) :
    Dense ((fockCore w : Submodule ℂ fockSpace) : Set fockSpace) := by sorry
