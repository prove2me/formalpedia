-- Prove2me | Theorems.hex_d5.hex_4f.Thm_BookProof_QuantumGravityFock_qgTwoLevel_esa
-- name    : BookProof.QuantumGravityFock.qgTwoLevel_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:46:13.323764+00:00
-- url     : https://prove2.me/theorems/d54feef4-aa07-4948-9098-edd346d3acd1
-- title:
--   `BookProof.QuantumGravityFock.qgTwoLevel_esa` (ext eps : ℕ → ℝ) : HasZeroDeficiencyOn (BookProof.NavierStokesFlow.FockOfFock.FockOfFockDom ℕ ℕ) (BookProof.NavierStokesFlow.FockOfFo
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuantumGravityFock`.
--
--   `BookProof.QuantumGravityFock.qgTwoLevel_esa` (ext eps : ℕ → ℝ) : HasZeroDeficiencyOn (BookProof.NavierStokesFlow.FockOfFock.FockOfFockDom ℕ ℕ) (BookProof.NavierStokesFlow.FockOfFock.hTwoLevel ext eps)
--
--   Formalization note: Lean 4 identifier `BookProof.QuantumGravityFock.qgTwoLevel_esa`.

-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.qgTwoLevel_esa
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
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
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow.FockOfFock
open BookProof.QuantumGravityFock



open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.FockOfFock BookProof.NavierStokesFlow.FullEsa
open BookProof.FarisLavine BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.HashimotoShiftInvert
open BookProof.FockSecondQuantization

noncomputable section

theorem BookProof.QuantumGravityFock.qgTwoLevel_esa (ext eps : ℕ → ℝ) :
    HasZeroDeficiencyOn (BookProof.NavierStokesFlow.FockOfFock.FockOfFockDom ℕ ℕ)
      (BookProof.NavierStokesFlow.FockOfFock.hTwoLevel ext eps) := by sorry
