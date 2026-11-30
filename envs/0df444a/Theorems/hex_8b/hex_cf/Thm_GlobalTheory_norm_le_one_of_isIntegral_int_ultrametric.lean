-- Prove2me | Theorems.hex_8b.hex_cf.Thm_GlobalTheory_norm_le_one_of_isIntegral_int_ultrametric
-- name    : GlobalTheory.norm_le_one_of_isIntegral_int_ultrametric
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:33:48.457334+00:00
-- url     : https://prove2.me/theorems/8bcfdc69-97eb-5cb4-a7be-48a9188f0ed4
-- title:
--   Global Theory: norm le one of is Integral int ultrametric
-- statement:
--   The Global Theory construction uses the norm le one of is Integral int ultrametric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingsSeparatingCombination.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingsSeparatingCombination.lean#L5-L10

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.norm_le_one_of_isIntegral_int_ultrametric {C : Type*} [NormedField C] [IsUltrametricDist C] {x : C} (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by sorry
