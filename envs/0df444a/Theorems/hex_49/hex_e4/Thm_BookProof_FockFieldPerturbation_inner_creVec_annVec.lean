-- Prove2me | Theorems.hex_49.hex_e4.Thm_BookProof_FockFieldPerturbation_inner_creVec_annVec
-- name    : BookProof.FockFieldPerturbation.inner_creVec_annVec
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:35:29.816985+00:00
-- url     : https://prove2.me/theorems/49e4714d-c475-47fe-b377-606abea94eb7
-- title:
--   `BookProof.FockFieldPerturbation.inner_creVec_annVec` (f : ℕ →₀ ℂ) (u v : FockAlg) : (inner ℂ (toLp u) (toLp (creVec f v)) : ℂ) = inner ℂ (toLp (annVec f u)) (toLp v)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockFieldPerturbation`.
--
--   `BookProof.FockFieldPerturbation.inner_creVec_annVec` (f : ℕ →₀ ℂ) (u v : FockAlg) : (inner ℂ (toLp u) (toLp (creVec f v)) : ℂ) = inner ℂ (toLp (annVec f u)) (toLp v)
--
--   Formalization note: Lean 4 identifier `BookProof.FockFieldPerturbation.inner_creVec_annVec`.

-- Generated from ChapterFockFieldPerturbation.lean — theorem BookProof.FockFieldPerturbation.inner_creVec_annVec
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

theorem BookProof.FockFieldPerturbation.inner_creVec_annVec (f : ℕ →₀ ℂ) (u v : FockAlg) :
    (inner ℂ (toLp u) (toLp (creVec f v)) : ℂ) = inner ℂ (toLp (annVec f u)) (toLp v) := by sorry
