-- Prove2me | Theorems.hex_9c.hex_e0.Thm_GlobalTheory_norm_le_one_of_isIntegral_int
-- name    : GlobalTheory.norm_le_one_of_isIntegral_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:08:01.996658+00:00
-- url     : https://prove2.me/theorems/9ce0486b-1dad-5cab-b1ba-4c39265ce2fc
-- title:
--   Global Theory: norm le one of is Integral int
-- statement:
--   The Global Theory construction uses the norm le one of is Integral int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsEmbeddingPadicAlgClPlace.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsEmbeddingPadicAlgClPlace.lean#L18-L39

import Mathlib
import Definitions.hex_b7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormSumLt
import Definitions.hex_74.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingPadicAlgClPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.norm_le_one_of_isIntegral_int {K : Type*} [NormedField K] [IsUltrametricDist K]
    {z : K} (hz : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by sorry
