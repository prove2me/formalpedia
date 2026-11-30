-- Prove2me | Theorems.hex_a0.hex_bb.Thm_BookProof_QuantumGravityFock_qgGhostCar_of_ne
-- name    : BookProof.QuantumGravityFock.qgGhostCar_of_ne
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:35:57.609994+00:00
-- url     : https://prove2.me/theorems/a0bb24c4-c0d0-4632-8479-861c6a3e826f
-- title:
--   `BookProof.QuantumGravityFock.qgGhostCar_of_ne` {j k : ℕ} (h : j ≠ k) (z : QGGraded) : ghostOp (fermAnn j) (ghostOp (fermCre k) z) + ghostOp (fermCre k) (ghostOp (fermAnn j) z) = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuantumGravityFock`.
--
--   `BookProof.QuantumGravityFock.qgGhostCar_of_ne` {j k : ℕ} (h : j ≠ k) (z : QGGraded) : ghostOp (fermAnn j) (ghostOp (fermCre k) z) + ghostOp (fermCre k) (ghostOp (fermAnn j) z) = 0
--
--   Formalization note: Lean 4 identifier `BookProof.QuantumGravityFock.qgGhostCar_of_ne`.

-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.qgGhostCar_of_ne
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

theorem BookProof.QuantumGravityFock.qgGhostCar_of_ne {j k : ℕ} (h : j ≠ k) (z : QGGraded) :
    ghostOp (fermAnn j) (ghostOp (fermCre k) z) + ghostOp (fermCre k) (ghostOp (fermAnn j) z)
      = 0 := by sorry
