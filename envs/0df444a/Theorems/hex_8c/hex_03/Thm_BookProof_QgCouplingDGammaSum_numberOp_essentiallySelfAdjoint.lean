-- Prove2me | Theorems.hex_8c.hex_03.Thm_BookProof_QgCouplingDGammaSum_numberOp_essentiallySelfAdjoint
-- name    : BookProof.QgCouplingDGammaSum.numberOp_essentiallySelfAdjoint
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:20:25.092914+00:00
-- url     : https://prove2.me/theorems/8c03e2e1-289c-4fb9-9b73-2aba7fb34b06
-- title:
--   `BookProof.QgCouplingDGammaSum.numberOp_essentiallySelfAdjoint` : EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp numberCol)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.numberOp_essentiallySelfAdjoint` : EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp numberCol)
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.numberOp_essentiallySelfAdjoint`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.numberOp_essentiallySelfAdjoint
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.numberOp_essentiallySelfAdjoint :
    EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp numberCol) := by sorry
