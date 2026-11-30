-- Prove2me | Theorems.hex_a0.hex_85.Thm_BookProof_ScalarDGamma_dGamma_scalar_essentiallySelfAdjointOn_fockCore
-- name    : BookProof.ScalarDGamma.dGamma_scalar_essentiallySelfAdjointOn_fockCore
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-02T13:16:17.135461+00:00
-- url     : https://prove2.me/theorems/a0851fd9-c017-4c7f-ac28-93259ead977f
-- title:
--   `BookProof.ScalarDGamma.dGamma_scalar_essentiallySelfAdjointOn_fockCore` {D : Submodule ℂ Hs.carrier} (hdense : Dense (D : Set Hs.carrier)) : EssentiallySelfAdjointOn (dsCore (fun
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalarDGammaEsa`.
--
--   `BookProof.ScalarDGamma.dGamma_scalar_essentiallySelfAdjointOn_fockCore` {D : Submodule ℂ Hs.carrier} (hdense : Dense (D : Set Hs.carrier)) : EssentiallySelfAdjointOn (dsCore (fun n : ℕ => fockSectorCore Hs ⊤ D n)) (dGammaCoreOp Hs ⊤ (scalarOp Hs c) D)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalarDGamma.dGamma_scalar_essentiallySelfAdjointOn_fockCore`.

-- Generated from ChapterScalarDGammaEsa.lean — theorem BookProof.ScalarDGamma.dGamma_scalar_essentiallySelfAdjointOn_fockCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Mathlib
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
open BookProof.DirectSumEsa
open BookProof.TensorCore
open BookProof.ScalarDGamma



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.TensorCore
open BookProof.SecondQuantizationCore

noncomputable section

variable (Hs : IPSpace) (c : ℝ)

theorem BookProof.ScalarDGamma.dGamma_scalar_essentiallySelfAdjointOn_fockCore {D : Submodule ℂ Hs.carrier}
    (hdense : Dense (D : Set Hs.carrier)) :
    EssentiallySelfAdjointOn (dsCore (fun n : ℕ => fockSectorCore Hs ⊤ D n))
      (dGammaCoreOp Hs ⊤ (scalarOp Hs c) D) := by sorry
