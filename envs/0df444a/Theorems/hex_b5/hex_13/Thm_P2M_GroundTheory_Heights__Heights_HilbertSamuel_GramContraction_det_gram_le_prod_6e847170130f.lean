-- Prove2me | Theorems.hex_b5.hex_13.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramContraction_det_gram_le_prod_6e847170130f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramContraction_det_gram_le_prod_6e847170130f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:22:02.414129+00:00
-- url     : https://prove2.me/theorems/b513b72c-b73b-5f77-9205-10a809ecbe7d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Contraction det gram le prod 6e847170130f: P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Contraction det gram le prod 6e847170130f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Contraction det gram le prod 6e847170130f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Contraction det gram le prod 6e847170130f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramContraction.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramContraction.lean#L12-L23

import Mathlib
import Definitions.hex_8d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegreeSteps
import Definitions.hex_76.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_DetGramLeProdNormSq
import Definitions.hex_35.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramContraction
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramContraction_det_gram_le_prod_6e847170130f {α : Type*} [Fintype α] [DecidableEq α] (y : α → V) :
    (Matrix.gram ℝ y).det ≤ ∏ a, ‖y a‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GramContraction».«det_gram_le_prod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramContraction_det_gram_le_prod_6e847170130f
