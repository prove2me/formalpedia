-- Prove2me | Theorems.hex_5e.hex_f8.Thm_BookProof_TruncationGapLift_quadForm_ge_of_le_ritzInf_on
-- name    : BookProof.TruncationGapLift.quadForm_ge_of_le_ritzInf_on
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T01:05:27.59804+00:00
-- url     : https://prove2.me/theorems/5ef87c68-0acd-4ffa-bfd1-c381c60eec66
-- title:
--   `BookProof.TruncationGapLift.quadForm_ge_of_le_ritzInf_on` (H : D →ₗ[ℂ] F) (hpos : ∀ x : D, 0 ≤ quadForm H x) {V : Submodule ℂ F} {mu : ℝ} (hmu : mu ≤ ritzInf H V) (x : D) (hx : (x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterTruncationGapLift`.
--
--   `BookProof.TruncationGapLift.quadForm_ge_of_le_ritzInf_on` (H : D →ₗ[ℂ] F) (hpos : ∀ x : D, 0 ≤ quadForm H x) {V : Submodule ℂ F} {mu : ℝ} (hmu : mu ≤ ritzInf H V) (x : D) (hx : (x : F) ∈ V) : mu * ‖(x : F)‖ ^ 2 ≤ quadForm H x
--
--   Formalization note: Lean 4 identifier `BookProof.TruncationGapLift.quadForm_ge_of_le_ritzInf_on`.

-- Generated from ChapterTruncationGapLift.lean — theorem BookProof.TruncationGapLift.quadForm_ge_of_le_ritzInf_on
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

theorem BookProof.TruncationGapLift.quadForm_ge_of_le_ritzInf_on (H : D →ₗ[ℂ] F)
    (hpos : ∀ x : D, 0 ≤ quadForm H x) {V : Submodule ℂ F} {mu : ℝ}
    (hmu : mu ≤ ritzInf H V) (x : D) (hx : (x : F) ∈ V) :
    mu * ‖(x : F)‖ ^ 2 ≤ quadForm H x := by sorry
