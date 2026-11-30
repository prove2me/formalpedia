-- Prove2me | Theorems.hex_6b.hex_b7.Thm_BookProof_FockFieldPerturbation_numberQuad_eq_sum
-- name    : BookProof.FockFieldPerturbation.numberQuad_eq_sum
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:21:38.334792+00:00
-- url     : https://prove2.me/theorems/6bb73cac-8d8b-4012-b773-ce00f2cede11
-- title:
--   `BookProof.FockFieldPerturbation.numberQuad_eq_sum` {u : FockAlg} {K : Finset ℕ} (hK : modes u ⊆ K) : numberQuad u = ∑ k ∈ K, ‖toLp (annA k u)‖ ^ 2
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockFieldPerturbation`.
--
--   `BookProof.FockFieldPerturbation.numberQuad_eq_sum` {u : FockAlg} {K : Finset ℕ} (hK : modes u ⊆ K) : numberQuad u = ∑ k ∈ K, ‖toLp (annA k u)‖ ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.FockFieldPerturbation.numberQuad_eq_sum`.

-- Generated from ChapterFockFieldPerturbation.lean — theorem BookProof.FockFieldPerturbation.numberQuad_eq_sum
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

theorem BookProof.FockFieldPerturbation.numberQuad_eq_sum {u : FockAlg} {K : Finset ℕ} (hK : modes u ⊆ K) :
    numberQuad u = ∑ k ∈ K, ‖toLp (annA k u)‖ ^ 2 := by sorry
