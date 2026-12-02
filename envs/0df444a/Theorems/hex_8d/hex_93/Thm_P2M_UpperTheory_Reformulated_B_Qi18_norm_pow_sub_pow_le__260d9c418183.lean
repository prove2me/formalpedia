-- Prove2me | Theorems.hex_8d.hex_93.Thm_P2M_UpperTheory_Reformulated_B_Qi18_norm_pow_sub_pow_le__260d9c418183
-- name    : P2M_UpperTheory_Reformulated_B_Qi18_norm_pow_sub_pow_le__260d9c418183
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:37:43.709291+00:00
-- url     : https://prove2.me/theorems/8d933fe1-263c-5523-854d-dcda45dfa47d
-- title:
--   P2 M Upper Theory Reformulated B Qi18 norm pow sub pow le  260d9c418183: P2 M Upper Theory Reformulated B Qi18 norm pow sub pow le  260d9c418183
-- statement:
--   The P2 M Upper Theory Reformulated B Qi18 norm pow sub pow le  260d9c418183 construction uses the P2 M Upper Theory Reformulated B Qi18 norm pow sub pow le  260d9c418183 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormPowSubPowLe.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormPowSubPowLe.lean#L3-L16

import Mathlib
import Definitions.hex_4b.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormPowSubPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qi18_norm_pow_sub_pow_le__260d9c418183.{u_1} :
    ∀ {K : Type u_1} [inst : NormedField K]
    [IsUltrametricDist K] (x y : K), ‖x‖ ≤ (1 : ℝ) → ‖y‖ ≤ (1 : ℝ) → ∀ (e : ℕ), ‖x ^ e - y ^ e‖ ≤ ‖x - y‖ := by sorry

alias «UpperTheory».«Reformulated».«B».«Qi18».«norm_pow_sub_pow_le».«» := P2M_UpperTheory_Reformulated_B_Qi18_norm_pow_sub_pow_le__260d9c418183
