-- Prove2me | Theorems.hex_d2.hex_2c.Thm_BookProof_QuantumGravityFock_qgDGamma_esa
-- name    : BookProof.QuantumGravityFock.qgDGamma_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:46:27.039992+00:00
-- url     : https://prove2.me/theorems/d22c1f05-f3d0-43ef-8eab-7003e5f3354d
-- title:
--   `BookProof.QuantumGravityFock.qgDGamma_esa` (omega : ℕ → ℝ) : HasZeroDeficiencyOn (BookProof.NavierStokesFlow.FockOfFock.FockDom ℕ) (BookProof.NavierStokesFlow.FockOfFock.dGamma om
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuantumGravityFock`.
--
--   `BookProof.QuantumGravityFock.qgDGamma_esa` (omega : ℕ → ℝ) : HasZeroDeficiencyOn (BookProof.NavierStokesFlow.FockOfFock.FockDom ℕ) (BookProof.NavierStokesFlow.FockOfFock.dGamma omega)
--
--   Formalization note: Lean 4 identifier `BookProof.QuantumGravityFock.qgDGamma_esa`.

-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.qgDGamma_esa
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

theorem BookProof.QuantumGravityFock.qgDGamma_esa (omega : ℕ → ℝ) :
    HasZeroDeficiencyOn (BookProof.NavierStokesFlow.FockOfFock.FockDom ℕ)
      (BookProof.NavierStokesFlow.FockOfFock.dGamma omega) := by sorry
