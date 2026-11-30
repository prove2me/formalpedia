-- Prove2me | Theorems.hex_ad.hex_88.Thm_BookProof_TensorSumChain_positionChain_esa
-- name    : BookProof.TensorSumChain.positionChain_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T15:11:20.403087+00:00
-- url     : https://prove2.me/theorems/ad88a190-dce7-4394-bb6e-c4111ba26f53
-- title:
--   `BookProof.TensorSumChain.positionChain_esa` (n : ℕ) : EssentiallySelfAdjointOn (chain posEsaOp (List.replicate n posEsaOp)).dom (chain posEsaOp (List.replicate n posEsaOp)).op
-- statement:
--   Prove the following Lean 4 theorem from `ChapterTensorSumChain`.
--
--   `BookProof.TensorSumChain.positionChain_esa` (n : ℕ) : EssentiallySelfAdjointOn (chain posEsaOp (List.replicate n posEsaOp)).dom (chain posEsaOp (List.replicate n posEsaOp)).op
--
--   Formalization note: Lean 4 identifier `BookProof.TensorSumChain.positionChain_esa`.

-- Generated from ChapterTensorSumChain.lean — theorem BookProof.TensorSumChain.positionChain_esa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_ad.hex_91.Def_ChapterTensorSumEsa
import Mathlib
import Definitions.hex_24.hex_ea.Def_ChapterTensorSumChain
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa



open scoped TensorProduct
open BookProof.FarisLavine BookProof.TensorCore

noncomputable section

theorem BookProof.TensorSumChain.positionChain_esa (n : ℕ) :
    EssentiallySelfAdjointOn (chain posEsaOp (List.replicate n posEsaOp)).dom
      (chain posEsaOp (List.replicate n posEsaOp)).op := by sorry
