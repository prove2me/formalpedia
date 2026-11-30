-- Prove2me | Theorems.hex_c9.hex_f5.Thm_BookProof_FockFieldPerturbation_abs_re_inner_fieldVec_le
-- name    : BookProof.FockFieldPerturbation.abs_re_inner_fieldVec_le
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:36:05.131732+00:00
-- url     : https://prove2.me/theorems/c9f51cd8-7cf6-42d4-ab8b-02dc01c99e44
-- title:
--   `BookProof.FockFieldPerturbation.abs_re_inner_fieldVec_le` (f : ℕ →₀ ℂ) (u : FockAlg) : |(inner ℂ (toLp u) (toLp (fieldVec f u)) : ℂ).re| ≤ 2 * l2norm f * Real.sqrt (numberQuad u)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockFieldPerturbation`.
--
--   `BookProof.FockFieldPerturbation.abs_re_inner_fieldVec_le` (f : ℕ →₀ ℂ) (u : FockAlg) : |(inner ℂ (toLp u) (toLp (fieldVec f u)) : ℂ).re| ≤ 2 * l2norm f * Real.sqrt (numberQuad u) * ‖toLp u‖
--
--   Formalization note: Lean 4 identifier `BookProof.FockFieldPerturbation.abs_re_inner_fieldVec_le`.

-- Generated from ChapterFockFieldPerturbation.lean — theorem BookProof.FockFieldPerturbation.abs_re_inner_fieldVec_le
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Mathlib
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.FockFieldPerturbation


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability

theorem BookProof.FockFieldPerturbation.abs_re_inner_fieldVec_le (f : ℕ →₀ ℂ) (u : FockAlg) :
    |(inner ℂ (toLp u) (toLp (fieldVec f u)) : ℂ).re|
      ≤ 2 * l2norm f * Real.sqrt (numberQuad u) * ‖toLp u‖ := by sorry
