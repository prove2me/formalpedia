-- Prove2me | Theorems.hex_d3.hex_d6.Thm_BookProof_QedFockGapChain_photonDispersion_nonneg
-- name    : BookProof.QedFockGapChain.photonDispersion_nonneg
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-30T22:44:07.868645+00:00
-- url     : https://prove2.me/theorems/d3d66649-07a8-44a1-9471-57f684d69330
-- title:
--   `BookProof.QedFockGapChain.photonDispersion_nonneg` (p : ℕ → ℝ) (k : ℕ) : 0 ≤ photonDispersion p k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQedFockGapChain`.
--
--   `BookProof.QedFockGapChain.photonDispersion_nonneg` (p : ℕ → ℝ) (k : ℕ) : 0 ≤ photonDispersion p k
--
--   Formalization note: Lean 4 identifier `BookProof.QedFockGapChain.photonDispersion_nonneg`.

-- Generated from ChapterQedFockGapChain.lean — theorem BookProof.QedFockGapChain.photonDispersion_nonneg
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_50.hex_87.Def_ChapterQedFockGapChain
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FarisLavine
open BookProof.HermiteGalerkin BookProof.HermiteCore
open BookProof.YangMillsFriedrichs
open MeasureTheory


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.QedFockGapChain.photonDispersion_nonneg (p : ℕ → ℝ) (k : ℕ) : 0 ≤ photonDispersion p k := by sorry
