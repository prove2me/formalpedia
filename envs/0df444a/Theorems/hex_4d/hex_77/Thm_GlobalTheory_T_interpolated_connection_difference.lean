-- Prove2me | Theorems.hex_4d.hex_77.Thm_GlobalTheory_T_interpolated_connection_difference
-- name    : GlobalTheory.T.interpolated_connection_difference
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:27:29.592059+00:00
-- url     : https://prove2.me/theorems/4d7774fc-feb3-4c81-9fa1-109d2e2058a8
-- title:
--   T: interpolated connection difference
-- statement:
--   The T construction uses the interpolated connection difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedConnectionDifferenceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedConnectionDifferenceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifference
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_a8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifferenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.interpolated_connection_difference : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {H₀ H : (ι → ℂ) → Matrix n n ℂ} {s : (ι → ℂ) → ℝ} {z : ι → ℂ}, MContDiffAt 1 H₀ z → MContDiffAt 1 H z → DifferentiableAt ℝ s z → IsUnit (H₀ z).det → IsUnit (H z).det → IsUnit (interp H₀ H s z).det → ∀ (ξ : ι → ℂ) (v w : n → ℂ), form (interp H₀ H s z) ((conn (interp H₀ H s) z ξ - conn H₀ z ξ) *ᵥ v) w = (s z : ℂ) * form (H z) ((conn H z ξ - conn H₀ z ξ) *ᵥ v) w + GlobalTheory.del (fun x => (s x : ℂ)) z ξ * (form (H z) v w - form (H₀ z) v w) := by sorry
