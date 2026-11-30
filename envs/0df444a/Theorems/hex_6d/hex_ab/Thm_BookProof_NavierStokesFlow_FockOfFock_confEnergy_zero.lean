-- Prove2me | Theorems.hex_6d.hex_ab.Thm_BookProof_NavierStokesFlow_FockOfFock_confEnergy_zero
-- name    : BookProof.NavierStokesFlow.FockOfFock.confEnergy_zero
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T06:44:03.642974+00:00
-- url     : https://prove2.me/theorems/6dabc2b2-212a-4901-af3c-c365e866e1cc
-- title:
--   `BookProof.NavierStokesFlow.FockOfFock.confEnergy_zero` (ω : M → ℝ) : confEnergy ω (0 : Conf M) = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockEsa`.
--
--   `BookProof.NavierStokesFlow.FockOfFock.confEnergy_zero` (ω : M → ℝ) : confEnergy ω (0 : Conf M) = 0
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockOfFock.confEnergy_zero`.

-- Generated from ChapterNavierStokesFockEsa.lean — theorem BookProof.NavierStokesFlow.FockOfFock.confEnergy_zero
import Mathlib
import Definitions.hex_b9.hex_03.Def_ChapterNavierStokesFockEsa
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockOfFock


open MeasureTheory



open FullEsa LagrangianEsa

variable {M : Type*} [DecidableEq M]

theorem BookProof.NavierStokesFlow.FockOfFock.confEnergy_zero (ω : M → ℝ) : confEnergy ω (0 : Conf M) = 0 := by sorry
