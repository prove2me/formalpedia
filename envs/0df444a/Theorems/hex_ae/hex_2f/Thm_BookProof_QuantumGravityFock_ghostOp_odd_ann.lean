-- Prove2me | Theorems.hex_ae.hex_2f.Thm_BookProof_QuantumGravityFock_ghostOp_odd_ann
-- name    : BookProof.QuantumGravityFock.ghostOp_odd_ann
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:36:42.949974+00:00
-- url     : https://prove2.me/theorems/ae2fa2b4-2e3f-461c-ba96-52c6519c8a8e
-- title:
--   `BookProof.QuantumGravityFock.ghostOp_odd_ann` (j : ℕ) (z : QGGraded) : qgGrade (ghostOp (fermAnn j) z) = - ghostOp (fermAnn j) (qgGrade z)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuantumGravityFock`.
--
--   `BookProof.QuantumGravityFock.ghostOp_odd_ann` (j : ℕ) (z : QGGraded) : qgGrade (ghostOp (fermAnn j) z) = - ghostOp (fermAnn j) (qgGrade z)
--
--   Formalization note: Lean 4 identifier `BookProof.QuantumGravityFock.ghostOp_odd_ann`.

-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.ghostOp_odd_ann
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_62.hex_ed.Def_ChapterQuantumGravityFock
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.QuantumGravityFock



open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.FockOfFock BookProof.NavierStokesFlow.FullEsa
open BookProof.FarisLavine BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.HashimotoShiftInvert
open BookProof.FockSecondQuantization

noncomputable section

theorem BookProof.QuantumGravityFock.ghostOp_odd_ann (j : ℕ) (z : QGGraded) :
    qgGrade (ghostOp (fermAnn j) z) = - ghostOp (fermAnn j) (qgGrade z) := by sorry
