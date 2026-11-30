-- Prove2me | Theorems.hex_75.hex_aa.Thm_GlobalTheory_T_nonvanishing_holomorphic_exp_log_convex
-- name    : GlobalTheory.T.nonvanishing_holomorphic_exp_log_convex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:00.360977+00:00
-- url     : https://prove2.me/theorems/75aa7eb1-6079-506f-9da7-2e2eed5a6ffb
-- title:
--   T: nonvanishing holomorphic exp log convex
-- statement:
--   The T construction uses the nonvanishing holomorphic exp log convex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonvanishingHolomorphicExpLogConvexStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonvanishingHolomorphicExpLogConvexStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvex
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonvanishing_holomorphic_exp_log_convex : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {V : Set F}, IsOpen V → Convex ℝ V → ∀ h : F → ℂ, DifferentiableOn ℂ h V → (∀ x ∈ V, h x ≠ 0) → ∃ a : F → ℂ, DifferentiableOn ℂ a V ∧ ∀ x ∈ V, h x = Complex.exp (a x) := by sorry
