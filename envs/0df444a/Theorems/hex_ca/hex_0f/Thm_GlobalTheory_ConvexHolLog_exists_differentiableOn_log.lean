-- Prove2me | Theorems.hex_ca.hex_0f.Thm_GlobalTheory_ConvexHolLog_exists_differentiableOn_log
-- name    : GlobalTheory.ConvexHolLog.exists_differentiableOn_log
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:41:16.7919+00:00
-- url     : https://prove2.me/theorems/ca0f12cc-b8ae-4898-b3bc-e87415c213d3
-- title:
--   Convex Hol Log: exists differentiable On log
-- statement:
--   The Convex Hol Log construction uses the exists differentiable On log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLogOnConvex.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLogOnConvex.lean#L7-L32

import Mathlib
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.ConvexHolLog

theorem GlobalTheory.ConvexHolLog.exists_differentiableOn_log : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {S : Set F}, Convex ℝ S → IsOpen S → ∀ f : F → ℂ, DifferentiableOn ℂ f S → (∀ x ∈ S, f x ≠ 0) →
    ∃ L : F → ℂ, DifferentiableOn ℂ L S ∧ ∀ x ∈ S, f x = Complex.exp (L x) := by sorry
