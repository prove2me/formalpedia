-- Prove2me | Theorems.hex_80.hex_81.Thm_BookProof_EsaPair_ESAPair_dGamma_essentiallySelfAdjoint
-- name    : BookProof.EsaPair.ESAPair.dGamma_essentiallySelfAdjoint
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:52:46.268358+00:00
-- url     : https://prove2.me/theorems/8081a5b2-d84f-4235-a769-5fd7cb3b325c
-- title:
--   `BookProof.EsaPair.ESAPair.dGamma_essentiallySelfAdjoint` : EssentiallySelfAdjointOn (dsCore (fun n : ℕ => fockSectorCore Hs P.closureDomain P.coreDomain n)) P.dGammaOp
-- statement:
--   Prove the following Lean 4 theorem from `ChapterEsaPairDGamma`.
--
--   `BookProof.EsaPair.ESAPair.dGamma_essentiallySelfAdjoint` : EssentiallySelfAdjointOn (dsCore (fun n : ℕ => fockSectorCore Hs P.closureDomain P.coreDomain n)) P.dGammaOp
--
--   Formalization note: Lean 4 identifier `BookProof.EsaPair.ESAPair.dGamma_essentiallySelfAdjoint`.

-- Generated from ChapterEsaPairDGamma.lean — theorem BookProof.EsaPair.ESAPair.dGamma_essentiallySelfAdjoint
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Mathlib
import Definitions.hex_ef.hex_b1.Def_ChapterEsaPairDGamma
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
open BookProof.DirectSumEsa
open BookProof.FockSecondQuantization
open BookProof.TensorCore



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.TensorCore
open BookProof.EsaPair
open BookProof.SecondQuantizationCore

noncomputable section

variable {Hs : IPSpace} (P : ESAPair Hs)

theorem BookProof.EsaPair.ESAPair.dGamma_essentiallySelfAdjoint :
    EssentiallySelfAdjointOn
      (dsCore (fun n : ℕ => fockSectorCore Hs P.closureDomain P.coreDomain n)) P.dGammaOp := by sorry
