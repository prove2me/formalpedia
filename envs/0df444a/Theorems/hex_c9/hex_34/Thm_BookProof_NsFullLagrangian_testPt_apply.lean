-- Prove2me | Theorems.hex_c9.hex_34.Thm_BookProof_NsFullLagrangian_testPt_apply
-- name    : BookProof.NsFullLagrangian.testPt_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-03T22:24:42.334904+00:00
-- url     : https://prove2.me/theorems/c934d581-0f09-4574-a365-d89a76afda16
-- title:
--   `BookProof.NsFullLagrangian.testPt_apply` (p : Fin n) (t : ℝ) (k : Fin 36) : testPt p t (ycoord p k) = locVal t k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFullLagrangianFock`.
--
--   `BookProof.NsFullLagrangian.testPt_apply` (p : Fin n) (t : ℝ) (k : Fin 36) : testPt p t (ycoord p k) = locVal t k
--
--   Formalization note: Lean 4 identifier `BookProof.NsFullLagrangian.testPt_apply`.

-- Generated from ChapterNavierStokesFullLagrangianFock.lean — theorem BookProof.NsFullLagrangian.testPt_apply
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_81.hex_7f.Def_ChapterQg3DGaugeFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_4e.hex_03.Def_ChapterNavierStokesFullLagrangianFock
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL



open MvPolynomial
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs BookProof.FriedrichsExtension
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.StoneBridge BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL
open BookProof.ChapterStoneResolvent

noncomputable section

variable {n : ℕ}

theorem BookProof.NsFullLagrangian.testPt_apply (p : Fin n) (t : ℝ) (k : Fin 36) :
    testPt p t (ycoord p k) = locVal t k := by sorry
