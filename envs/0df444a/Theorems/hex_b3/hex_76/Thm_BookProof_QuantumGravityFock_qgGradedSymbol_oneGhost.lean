-- Prove2me | Theorems.hex_b3.hex_76.Thm_BookProof_QuantumGravityFock_qgGradedSymbol_oneGhost
-- name    : BookProof.QuantumGravityFock.qgGradedSymbol_oneGhost
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:37:07.458907+00:00
-- url     : https://prove2.me/theorems/b376a031-ed64-47f7-adde-9379cfe8bfab
-- title:
--   `BookProof.QuantumGravityFock.qgGradedSymbol_oneGhost` (omega g : ℕ → ℝ) (a : ℕ) : qgGradedSymbol omega g (0, ({a} : FermConf)) = g a
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuantumGravityFock`.
--
--   `BookProof.QuantumGravityFock.qgGradedSymbol_oneGhost` (omega g : ℕ → ℝ) (a : ℕ) : qgGradedSymbol omega g (0, ({a} : FermConf)) = g a
--
--   Formalization note: Lean 4 identifier `BookProof.QuantumGravityFock.qgGradedSymbol_oneGhost`.

-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.qgGradedSymbol_oneGhost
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
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Mathlib
import Definitions.hex_62.hex_ed.Def_ChapterQuantumGravityFock
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_77.hex_e3.Def_ChapterYangMillsGhostSector
open BookProof.FockOneParticleGap
open BookProof.YangMillsGhost
open BookProof.QuantumGravityFock



open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.FockOfFock BookProof.NavierStokesFlow.FullEsa
open BookProof.FarisLavine BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.HashimotoShiftInvert
open BookProof.FockSecondQuantization

noncomputable section

theorem BookProof.QuantumGravityFock.qgGradedSymbol_oneGhost (omega g : ℕ → ℝ) (a : ℕ) :
    qgGradedSymbol omega g (0, ({a} : FermConf)) = g a := by sorry
