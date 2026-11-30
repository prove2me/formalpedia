-- Prove2me | Theorems.hex_82.hex_46.Thm_BookProof_TruncationGapLift_gap_of_uniform_truncated_gap
-- name    : BookProof.TruncationGapLift.gap_of_uniform_truncated_gap
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T01:04:43.788495+00:00
-- url     : https://prove2.me/theorems/82467903-d86f-4e33-a80a-3bb98302ca72
-- title:
--   `BookProof.TruncationGapLift.gap_of_uniform_truncated_gap` (b : HilbertBasis ℕ ℂ F) (H : finiteModeDomain b →ₗ[ℂ] F) {mu : ℝ} (htrunc : ∀ m : ℕ, ∀ x : finiteModeDomain b, (x : F) ∈
-- statement:
--   Prove the following Lean 4 theorem from `ChapterTruncationGapLift`.
--
--   `BookProof.TruncationGapLift.gap_of_uniform_truncated_gap` (b : HilbertBasis ℕ ℂ F) (H : finiteModeDomain b →ₗ[ℂ] F) {mu : ℝ} (htrunc : ∀ m : ℕ, ∀ x : finiteModeDomain b, (x : F) ∈ galerkinSpan b m → mu * ‖(x : F)‖ ^ 2 ≤ quadForm H x) (v : finiteModeDomain b) : mu * ‖(v : F)‖ ^ 2 ≤ quadForm H v
--
--   Formalization note: Lean 4 identifier `BookProof.TruncationGapLift.gap_of_uniform_truncated_gap`.

-- Generated from ChapterTruncationGapLift.lean — theorem BookProof.TruncationGapLift.gap_of_uniform_truncated_gap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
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
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
open BookProof.HermiteGalerkin
open BookProof.TruncationGapLift


noncomputable section


open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.BandEnclosure
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.YangMillsFockGapChain

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {D : Submodule ℂ F}

theorem BookProof.TruncationGapLift.gap_of_uniform_truncated_gap (b : HilbertBasis ℕ ℂ F)
    (H : finiteModeDomain b →ₗ[ℂ] F) {mu : ℝ}
    (htrunc : ∀ m : ℕ, ∀ x : finiteModeDomain b, (x : F) ∈ galerkinSpan b m →
      mu * ‖(x : F)‖ ^ 2 ≤ quadForm H x)
    (v : finiteModeDomain b) : mu * ‖(v : F)‖ ^ 2 ≤ quadForm H v := by sorry
