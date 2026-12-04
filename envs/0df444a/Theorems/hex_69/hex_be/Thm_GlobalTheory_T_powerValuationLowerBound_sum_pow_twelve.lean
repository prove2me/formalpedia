-- Prove2me | Theorems.hex_69.hex_be.Thm_GlobalTheory_T_powerValuationLowerBound_sum_pow_twelve
-- name    : GlobalTheory.T.powerValuationLowerBound_sum_pow_twelve
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:42:19.994236+00:00
-- url     : https://prove2.me/theorems/69bedd6f-69c9-5e28-8a61-5df7c2e2ebe4
-- title:
--   T: power Valuation Lower Bound sum pow twelve
-- statement:
--   The T construction uses the power Valuation Lower Bound sum pow twelve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerValuationLowerBoundSumPowTwelveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerValuationLowerBoundSumPowTwelveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerValuationLowerBoundSumPowTwelve
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerValuationLowerBoundSumPowTwelveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.powerValuationLowerBound_sum_pow_twelve : ∀ (l : ℕ), l.Prime → ∀ (r : ℝ) (J : Type) [Fintype J] (u x : J → ℂ), (∀ j, IntAt l (u j)) → (∀ j, GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.ValGe_vp l r (x j ^ 12)) → GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.ValGe_vp l r ((∑ j, u j * x j) ^ 12) := by sorry
