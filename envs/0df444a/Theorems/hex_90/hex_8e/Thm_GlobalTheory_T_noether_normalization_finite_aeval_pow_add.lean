-- Prove2me | Theorems.hex_90.hex_8e.Thm_GlobalTheory_T_noether_normalization_finite_aeval_pow_add
-- name    : GlobalTheory.T.noether_normalization_finite_aeval_pow_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:24:21.63666+00:00
-- url     : https://prove2.me/theorems/908ebece-d577-5fb0-822f-458e4c261b78
-- title:
--   T: noether normalization finite aeval pow add
-- statement:
--   The T construction uses the noether normalization finite aeval pow add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NoetherNormalizationFiniteAevalPowAddStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NoetherNormalizationFiniteAevalPowAddStatement.lean#L6-L7

import Mathlib
import Definitions.hex_91.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoetherNormalizationFiniteAevalPowAdd
import Mathlib
import Definitions.hex_cb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoetherNormalizationFiniteAevalPowAddStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.noether_normalization_finite_aeval_pow_add : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (t a : A), (Polynomial.aeval (R := k) t).Finite → ∃ M : ℕ, (Polynomial.aeval (R := k) (t ^ M + a)).Finite := by sorry
