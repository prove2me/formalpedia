-- Prove2me | Theorems.hex_c5.hex_6c.Thm_GlobalTheory_IntegralNormAlgebraMap_norm_le_one_of_isIntegral
-- name    : GlobalTheory.IntegralNormAlgebraMap.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:02:35.672433+00:00
-- url     : https://prove2.me/theorems/c56cc2c3-f88c-47e0-80ff-88ee35613f43
-- title:
--   Integral Norm Algebra Map: norm le one of is Integral
-- statement:
--   The Integral Norm Algebra Map construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegralBis.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegralBis.lean#L10-L21

import Mathlib
import Definitions.hex_3f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormAlgebraMap

theorem GlobalTheory.IntegralNormAlgebraMap.norm_le_one_of_isIntegral {l : ℕ} [Fact (Nat.Prime l)] (x : PadicAlgCl l)
    (hx : IsIntegral ℤ_[l] x) : ‖x‖ ≤ (1 : ℝ) := by sorry
