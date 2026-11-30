-- Prove2me | Theorems.hex_ce.hex_af.Thm_P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_pow_mul_8b3726fcb2ff
-- name    : P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_pow_mul_8b3726fcb2ff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:48.94728+00:00
-- url     : https://prove2.me/theorems/ceaf0700-d6be-53fd-b247-956a123e0135
-- title:
--   P2 M Ground Theory Heights  Heights Monomial Norm Lower Bound factorial le pow mul 8b3726fcb2ff: P2 M Ground Theory Heights  Heights Monomial Norm Lower Bound factorial le pow mul 8b3726fcb2ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Monomial Norm Lower Bound factorial le pow mul 8b3726fcb2ff construction uses the P2 M Ground Theory Heights  Heights Monomial Norm Lower Bound factorial le pow mul 8b3726fcb2ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PMonomialNormLowerBound.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PMonomialNormLowerBound.lean#L24-L36

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_06.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PMonomialNormLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Finset

theorem P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_pow_mul_8b3726fcb2ff (i n : ℕ) (hi : 1 ≤ i) :
    (n + i - 1).factorial ≤ (n + i) ^ i * n.factorial * (i - 1).factorial := by sorry

alias «GroundTheory».«Heights₂».«Heights».«MonomialNormLowerBound».«factorial_le_pow_mul» := P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_pow_mul_8b3726fcb2ff
