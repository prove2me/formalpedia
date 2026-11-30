-- Prove2me | Theorems.hex_a6.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramContraction_gram_comb_93accd0c1ea2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramContraction_gram_comb_93accd0c1ea2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:21.204198+00:00
-- url     : https://prove2.me/theorems/a62af518-f318-4473-890d-af8b57277471
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Contraction gram comb 93accd0c1ea2: P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Contraction gram comb 93accd0c1ea2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Contraction gram comb 93accd0c1ea2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Contraction gram comb 93accd0c1ea2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramContraction.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramContraction.lean#L25-L30

import Mathlib
import Definitions.hex_8d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegreeSteps
import Definitions.hex_76.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_DetGramLeProdNormSq
import Definitions.hex_35.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramContraction
import Theorems.hex_89.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HadamardGramBound_gram_comb_bc947bb4ac6f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.GramContraction
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramContraction_gram_comb_93accd0c1ea2 {α : Type*} [Fintype α] (M : Matrix α α ℝ) (y : α → V) :
    Matrix.gram ℝ (fun a => ∑ b, M a b • y b) = M * Matrix.gram ℝ y * M.transpose := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GramContraction».«gram_comb» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramContraction_gram_comb_93accd0c1ea2
