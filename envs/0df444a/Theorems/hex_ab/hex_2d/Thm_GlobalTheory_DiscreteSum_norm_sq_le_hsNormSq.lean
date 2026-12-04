-- Prove2me | Theorems.hex_ab.hex_2d.Thm_GlobalTheory_DiscreteSum_norm_sq_le_hsNormSq
-- name    : GlobalTheory.DiscreteSum.norm_sq_le_hsNormSq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:22:53.764499+00:00
-- url     : https://prove2.me/theorems/ab2d76a1-54d0-58e5-9855-4fab136a2b92
-- title:
--   Discrete Sum: norm sq le hs Norm Sq
-- statement:
--   The Discrete Sum construction uses the norm sq le hs Norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L16-L26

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

theorem GlobalTheory.DiscreteSum.norm_sq_le_hsNormSq {T : H →L[ℂ] K} (h : IsHilbertSchmidt T) : ‖T‖ ^ 2 ≤ hsNormSq T := by sorry
