-- Prove2me | Theorems.hex_8f.hex_b8.Thm_BookProof_QuantumGravityFock_qgGradedFock_esa
-- name    : BookProof.QuantumGravityFock.qgGradedFock_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:37:56.650714+00:00
-- url     : https://prove2.me/theorems/8fb87127-22fc-4c0f-bf82-591de8718907
-- title:
--   `BookProof.QuantumGravityFock.qgGradedFock_esa` (omega g : ℕ → ℝ) : HasZeroDeficiencyOn (lpFiniteModes GradedIdx) (qgGradedHam omega g)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuantumGravityFock`.
--
--   `BookProof.QuantumGravityFock.qgGradedFock_esa` (omega g : ℕ → ℝ) : HasZeroDeficiencyOn (lpFiniteModes GradedIdx) (qgGradedHam omega g)
--
--   Formalization note: Lean 4 identifier `BookProof.QuantumGravityFock.qgGradedFock_esa`.

-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.qgGradedFock_esa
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
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
open BookProof.QuantumGravityFock



open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.FockOfFock BookProof.NavierStokesFlow.FullEsa
open BookProof.FarisLavine BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.HashimotoShiftInvert
open BookProof.FockSecondQuantization

noncomputable section

theorem BookProof.QuantumGravityFock.qgGradedFock_esa (omega g : ℕ → ℝ) :
    HasZeroDeficiencyOn (lpFiniteModes GradedIdx) (qgGradedHam omega g) := by sorry
