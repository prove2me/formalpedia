-- Prove2me | Theorems.hex_c3.hex_21.Thm_GlobalTheory_DiscreteSum_isCompactOperator_of_isHilbertSchmidt
-- name    : GlobalTheory.DiscreteSum.isCompactOperator_of_isHilbertSchmidt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:22:51.002583+00:00
-- url     : https://prove2.me/theorems/c321e19a-6659-53e4-b95a-7efb8e5c805a
-- title:
--   Discrete Sum: is Compact Operator of is Hilbert Schmidt
-- statement:
--   The Discrete Sum construction uses the is Compact Operator of is Hilbert Schmidt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L28-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L28-L54

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.DiscreteSum
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem GlobalTheory.DiscreteSum.isCompactOperator_of_isHilbertSchmidt {T : H →L[ℂ] K} (h : IsHilbertSchmidt T) : IsCompactOperator T := by sorry
