-- Prove2me | Theorems.hex_b2.hex_d9.Thm_BookProof_SecondQuantizationCore_isGraphCore_fockSectorCore
-- name    : BookProof.SecondQuantizationCore.isGraphCore_fockSectorCore
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:48:42.431186+00:00
-- url     : https://prove2.me/theorems/b2d93eac-ed18-46ff-8184-b2f5cd2fe0c5
-- title:
--   `BookProof.SecondQuantizationCore.isGraphCore_fockSectorCore` (hcore : IsGraphCore D A) (n : ℕ) : IsGraphCore (fockSectorCore Hs D₂ D n) (fockSectorOp Hs D₂ A n)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSecondQuantizationCoreEsa`.
--
--   `BookProof.SecondQuantizationCore.isGraphCore_fockSectorCore` (hcore : IsGraphCore D A) (n : ℕ) : IsGraphCore (fockSectorCore Hs D₂ D n) (fockSectorOp Hs D₂ A n)
--
--   Formalization note: Lean 4 identifier `BookProof.SecondQuantizationCore.isGraphCore_fockSectorCore`.

-- Generated from ChapterSecondQuantizationCoreEsa.lean — theorem BookProof.SecondQuantizationCore.isGraphCore_fockSectorCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.DirectSumEsa
open BookProof.GraphCore
open BookProof.TensorCore
open BookProof.SecondQuantizationCore



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.TensorCore BookProof.DirectSumEsa

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.SecondQuantizationCore.isGraphCore_fockSectorCore (hcore : IsGraphCore D A) (n : ℕ) :
    IsGraphCore (fockSectorCore Hs D₂ D n) (fockSectorOp Hs D₂ A n) := by sorry
