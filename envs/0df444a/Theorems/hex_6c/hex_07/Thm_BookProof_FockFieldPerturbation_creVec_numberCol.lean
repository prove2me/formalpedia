-- Prove2me | Theorems.hex_6c.hex_07.Thm_BookProof_FockFieldPerturbation_creVec_numberCol
-- name    : BookProof.FockFieldPerturbation.creVec_numberCol
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:21:11.644314+00:00
-- url     : https://prove2.me/theorems/6c07a461-6390-4220-a68f-686c752e9c35
-- title:
--   `BookProof.FockFieldPerturbation.creVec_numberCol` (k : ℕ) (x : FockAlg) : creVec (numberCol k) x = creA k x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockFieldPerturbation`.
--
--   `BookProof.FockFieldPerturbation.creVec_numberCol` (k : ℕ) (x : FockAlg) : creVec (numberCol k) x = creA k x
--
--   Formalization note: Lean 4 identifier `BookProof.FockFieldPerturbation.creVec_numberCol`.

-- Generated from ChapterFockFieldPerturbation.lean — theorem BookProof.FockFieldPerturbation.creVec_numberCol
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Mathlib
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.FockFieldPerturbation


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability

theorem BookProof.FockFieldPerturbation.creVec_numberCol (k : ℕ) (x : FockAlg) : creVec (numberCol k) x = creA k x := by sorry
