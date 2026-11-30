-- Prove2me | Theorems.hex_be.hex_94.Thm_BookProof_TruncationGapLift_basis_mem_tailSpan
-- name    : BookProof.TruncationGapLift.basis_mem_tailSpan
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T01:03:57.512074+00:00
-- url     : https://prove2.me/theorems/be9471d0-b67b-4476-b700-c985deea08af
-- title:
--   `BookProof.TruncationGapLift.basis_mem_tailSpan` (b : HilbertBasis ℕ ℂ F) {i m : ℕ} (him : m ≤ i) : b i ∈ tailSpan b m
-- statement:
--   Prove the following Lean 4 theorem from `ChapterTruncationGapLift`.
--
--   `BookProof.TruncationGapLift.basis_mem_tailSpan` (b : HilbertBasis ℕ ℂ F) {i m : ℕ} (him : m ≤ i) : b i ∈ tailSpan b m
--
--   Formalization note: Lean 4 identifier `BookProof.TruncationGapLift.basis_mem_tailSpan`.

-- Generated from ChapterTruncationGapLift.lean — theorem BookProof.TruncationGapLift.basis_mem_tailSpan
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_97.hex_57.Def_ChapterYangMillsFockGapChain
import Mathlib
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
open BookProof.TruncationGapLift


noncomputable section


open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.BandEnclosure
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.YangMillsFockGapChain

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.TruncationGapLift.basis_mem_tailSpan (b : HilbertBasis ℕ ℂ F) {i m : ℕ} (him : m ≤ i) :
    b i ∈ tailSpan b m := by sorry
