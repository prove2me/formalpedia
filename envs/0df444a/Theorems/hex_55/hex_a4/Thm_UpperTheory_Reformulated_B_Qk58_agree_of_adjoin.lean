-- Prove2me | Theorems.hex_55.hex_a4.Thm_UpperTheory_Reformulated_B_Qk58_agree_of_adjoin
-- name    : UpperTheory.Reformulated.B.Qk58.agree_of_adjoin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:55.630761+00:00
-- url     : https://prove2.me/theorems/55a4fac9-d913-4566-bab8-11d7418904cd
-- title:
--   Qk58: agree of adjoin
-- statement:
--   The Qk58 construction uses the agree of adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AgreeOfAdjoin.lean#L5-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AgreeOfAdjoin.lean#L5-L17

import Mathlib
import Definitions.hex_c3.hex_9d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AgreeOfAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField TensorProduct Matrix Pointwise NumberField Topology ContDiff NNReal ENNReal Polynomial DirectSum BigOperators InnerProductSpace Manifold

theorem UpperTheory.Reformulated.B.Qk58.agree_of_adjoin :
    ∀ {E : Type} [inst : Field E]
    [inst_1 : NumberField E] (φ ψ : E →+* ℂ) {a b : E},
    (φ : E → ℂ) a = (ψ : E → ℂ) a → b ∈ ℚ⟮a⟯ → (φ : E → ℂ) b = (ψ : E → ℂ) b := by sorry
