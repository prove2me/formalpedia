-- Prove2me | Theorems.hex_4c.hex_a4.Thm_BookProof_FockInteractionStability_interaction_form_bound
-- name    : BookProof.FockInteractionStability.interaction_form_bound
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-06T10:11:34.219979+00:00
-- url     : https://prove2.me/theorems/4ca4ad0f-ab89-4b66-8734-d953f36cf5fb
-- title:
--   `BookProof.FockInteractionStability.interaction_form_bound` [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (x : E) : |(inner ℂ x (V x) : ℂ).re| ≤ ‖V‖ * ‖x‖ ^ 2
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockInteractionStability`.
--
--   `BookProof.FockInteractionStability.interaction_form_bound` [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (x : E) : |(inner ℂ x (V x) : ℂ).re| ≤ ‖V‖ * ‖x‖ ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.FockInteractionStability.interaction_form_bound`.

-- Generated from ChapterFockInteractionStability.lean — theorem BookProof.FockInteractionStability.interaction_form_bound
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
open BookProof.FockInteractionStability

variable {E : Type*} [NormedAddCommGroup E]


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap
open BookProof.FarisLavine BookProof.NavierStokesFlow

theorem BookProof.FockInteractionStability.interaction_form_bound [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (x : E) :
    |(inner ℂ x (V x) : ℂ).re| ≤ ‖V‖ * ‖x‖ ^ 2 := by sorry
